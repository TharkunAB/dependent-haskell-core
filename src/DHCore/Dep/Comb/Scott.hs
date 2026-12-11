{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Stage 1 of verified combinator compilation: Scott-encoding simulation from
pure erased runtime terms ('RTerm') and well-typed Dependent Core ('Expr') to
weak call-by-name untyped lambda reduction ('LamStep').

See Note [Pure fragment and arity-safe Scott simulation].
-}
module DHCore.Dep.Comb.Scott (
    -- * Weak call-by-name lambda reduction
    LamStep (..),
    LamStepsTo,
    lamStepAppList,
    lamStepsAppL,
    lamStepsAppList,

    -- * De Bruijn shifting, substitution, and parallel substitution lemmas for LTerm
    shiftShiftL,
    substShiftL,
    shiftSubstL,
    shiftSubstLGe,
    substSubstL,
    shiftLShiftLN,
    shiftLNShiftL,
    substLNShiftLN,
    psubstLNil,
    psubstLShift0,
    psubstLCons,
    psubstLShiftLN,
    psubstLAppList,

    -- * Pure fragment predicates and Scott-encoding translation lemmas
    PureSlots (..),
    PureRTerm (..),
    PureRTerms (..),
    pureRTermShift,
    pureRTermSubst,
    pureRTermApplyOrd,
    rtermToLamShift,
    rtermToLamSubst,
    rtermToLamApplyOrd,

    -- * Arity-safe runtime stepping and Stage 1 simulation theorems
    AritySafeStep (..),
    aritySafeStepPure,
    scottStep,
    scottSteps,
    typedStepToAritySafe,
    typedStepsToAritySafe,
    typedStepsToLam,

    -- * Observable Scott constructor probing
    probeListLLen,
    probeListLLookup,
    scottConArgsProbe,
    scottConProbe,
) where

import DHCore.Dep.Comb.Lambda (
    LTerm (..),
    appList (..),
    appProbesL (..),
    conCount (..),
    conListLen (..),
    declConCount (..),
    lookupAtDepthL (..),
    lookupTailL (..),
    lowerArgs (..),
    probeListL (..),
    psubstL (..),
    psubstLList (..),
    revAccL (..),
    revL (..),
    rtermToLam (..),
    rtermsToLam (..),
    scottCon (..),
    shiftL (..),
    shiftLList (..),
    shiftLN (..),
    shiftLNList (..),
    subNat (..),
    substL (..),
    substLList (..),
    wrapLams (..),
 )
import DHCore.Dep.Context (tConSpineConApp)
import DHCore.Dep.EraseThm (eraseStep)
import DHCore.Dep.EraseThm.CallByNeed (lookupAlt)
import DHCore.Dep.EraseThm.Runtime (
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
 )
import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step (
    AtIrrel (..),
    RStep (..),
    RValue (..),
    eraseOpenPack,
    eraseSubstEs,
    eraseTerm (..),
    eraseTerms (..),
    irrelSubst,
    rApplyOrd (..),
    rValueNoStep,
    stepTarget,
 )
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Sig (AlgDecl (..), AlgEq (..), Con (..), Decl (..), LookupAlg (..), Sig, lookupAlgUnique, lookupUnique, lookupVal, slotOrder (..))
import DHCore.Dep.Step (Step (..), StepsTo, pushedParts)
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldStep (..), FieldsReady (..), LazySlot (..), disjointFields)
import DHCore.Dep.Syntax (
    Expr (..),
    MatchFlag (..),
    SlotTag (..),
    Ty (..),
    appendTys (..),
    applyTyArgs (..),
    replE (..),
    shiftRepl (..),
    substEs (..),
    tConApp (..),
    tConSpineAcc (..),
    termRepl (..),
    typeRepl (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (AltsOk (..), AltsROk (..), Entry (..), HasKind, HasType (..), KArgs (..), LookupEntry (..), WfSig)
import Data.Kind (Type)
import Data.Lambda.Substitution.Dependent
import Data.List.Dependent.All (Lookup (..))
import Data.List.Thinning.Dependent (
    Len (..),
    shiftVar (..),
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVarE,
    thick (..),
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusSucc, plusZero)
import Data.Nat.Order.Dependent (
    LE (..),
    LTNat,
    Tri (..),
    leAddR,
    leRefl,
    leSuccR,
    leTrans,
    ltLeTrans,
    tri,
 )
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..), starSingle, starTrans)
import Data.Retained.Dependent (Is (..), Is2 (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Pure fragment and arity-safe Scott simulation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Stage 1 translates erased runtime terms ('RTerm') to untyped lambda terms
('LTerm') using Scott constructors ('scottCon'). Two preconditions delineate
the exact verified fragment:

  1. Literal-free purity ('PureRTerm' / 'PureSlots'): excludes 'RLit',
     'RCaseLit', and 'TagPrim' constructor slots, which have no native
     unboxed machine representation in pure Iota. 'PureRTerm' is closed under
     shifting, substitution, 'rApplyOrd', and every pure runtime step.
  2. Case arity alignment ('AritySafeStep'): an untyped 'RCase' or 'RCaseR'
     on @RCon d i ord es@ requires @Len alts (conCount sig d)@ so that the
     @n@-argument Scott selector receives exactly @n@ alternative arguments.
     For every closed well-typed 'Expr' ('HasType sig [] e a'), 'AltsOk' and
     'AltsROk' certify this length automatically along every 'StepsTo' trace
     ('typedStepsToLam').
-}

--------------------------------------------------------------------------------
-- Part 3: Pure fragment predicates and Scott-encoding translation lemmas
--------------------------------------------------------------------------------

-- | Pure constructor fields: no strict primitive 'TagPrim' slots, and every runtime field is 'PureRTerm'.
type PureSlots :: List SlotTag -> List RTerm -> Type
data PureSlots ord es where
    PSEnd :: PureSlots [] []
    PSErased :: ErasedSlot t -> PureSlots ord es -> PureSlots (t : ord) es
    PSTm :: PureRTerm e -> PureSlots ord es -> PureSlots (TagTm : ord) (e : es)

-- | Pure literal-free runtime terms ('RLit', 'RCaseLit', and 'TagPrim' excluded).
type PureRTerm :: RTerm -> Type
data PureRTerm e where
    PRTVar :: PureRTerm (RVar x)
    PRTLam :: PureRTerm b -> PureRTerm (RLam b)
    PRTApp :: PureRTerm f -> PureRTerm a -> PureRTerm (RApp f a)
    PRTBox :: PureRTerm b -> PureRTerm (RBox b)
    PRTUnbox :: PureRTerm e -> PureRTerm (RUnbox e)
    PRTCoLam :: PureRTerm b -> PureRTerm (RCoLam b)
    PRTCoApp :: PureRTerm e -> PureRTerm (RCoApp e)
    PRTCon :: PureSlots ord es -> PureRTerm (RCon d i ord es)
    PRTCase :: PureRTerm e -> PureRTerms alts -> PureRTerm (RCase e alts)
    PRTCaseR :: PureRTerm e -> PureRTerms alts -> PureRTerm (RCaseR e alts)
    PRTLet :: PureRTerm e -> PureRTerm b -> PureRTerm (RLet e b)
    PRTFix :: PureRTerm e -> PureRTerm (RFix e)
    PRTAbsurd :: PureRTerm RAbsurd

-- | Pointwise 'PureRTerm' over a list of runtime terms.
type PureRTerms :: List RTerm -> Type
data PureRTerms es where
    PRTsNil :: PureRTerms []
    PRTsCons :: PureRTerm e -> PureRTerms es -> PureRTerms (e : es)

pureSlotsNoFieldStep :: PureSlots ord es -> FieldStep RLit RStep ord es fs -> r
pureSlotsNoFieldStep PSEnd st = case st of {}
pureSlotsNoFieldStep (PSErased _ rest) (FieldPastErased _ st) = pureSlotsNoFieldStep rest st
pureSlotsNoFieldStep (PSErased e _) (FieldPastLazy l _) = disjointFields e l
pureSlotsNoFieldStep (PSErased e _) (FieldHere _) = case e of {}
pureSlotsNoFieldStep (PSErased e _) (FieldPastPrim _) = case e of {}
pureSlotsNoFieldStep (PSTm _ rest) (FieldPastLazy _ st) = pureSlotsNoFieldStep rest st
pureSlotsNoFieldStep (PSTm _ _) (FieldPastErased e _) = case e of {}

pureSlotsShift :: foreach (c :: Nat) (ord :: List SlotTag) (es :: List RTerm) -> PureSlots ord es -> PureSlots ord (shiftRTerms c es)
pureSlotsShift c ord es ps = case ps of
    PSEnd -> PSEnd
    PSErased t rest -> case ord of
        _ : ord' -> PSErased t (pureSlotsShift c ord' es rest)
    PSTm pe rest -> case ord of
        _ : ord' -> case es of
            e : es' -> PSTm (pureRTermShift c e pe) (pureSlotsShift c ord' es' rest)

pureRTermShift :: foreach (c :: Nat) (e :: RTerm) -> PureRTerm e -> PureRTerm (shiftRTerm c e)
pureRTermShift _ _ PRTVar = PRTVar
pureRTermShift c (RLam b) (PRTLam pb) = PRTLam (pureRTermShift (Succ c) b pb)
pureRTermShift c (RApp f a) (PRTApp pf pa) = PRTApp (pureRTermShift c f pf) (pureRTermShift c a pa)
pureRTermShift c (RBox b) (PRTBox pb) = PRTBox (pureRTermShift (Succ c) b pb)
pureRTermShift c (RUnbox e) (PRTUnbox pe) = PRTUnbox (pureRTermShift c e pe)
pureRTermShift c (RCoLam b) (PRTCoLam pb) = PRTCoLam (pureRTermShift (Succ c) b pb)
pureRTermShift c (RCoApp e) (PRTCoApp pe) = PRTCoApp (pureRTermShift c e pe)
pureRTermShift c (RCon _ _ ord es) (PRTCon ps) = PRTCon (pureSlotsShift c ord es ps)
pureRTermShift c (RCase e alts) (PRTCase pe pas) = PRTCase (pureRTermShift c e pe) (pureRTermsShift c alts pas)
pureRTermShift c (RCaseR e alts) (PRTCaseR pe pas) = PRTCaseR (pureRTermShift c e pe) (pureRTermsShift c alts pas)
pureRTermShift c (RLet e b) (PRTLet pe pb) = PRTLet (pureRTermShift c e pe) (pureRTermShift (Succ c) b pb)
pureRTermShift c (RFix e) (PRTFix pe) = PRTFix (pureRTermShift (Succ c) e pe)
pureRTermShift _ _ PRTAbsurd = PRTAbsurd

pureRTermsShift :: foreach (c :: Nat) (es :: List RTerm) -> PureRTerms es -> PureRTerms (shiftRTerms c es)
pureRTermsShift _ [] PRTsNil = PRTsNil
pureRTermsShift c (e : es) (PRTsCons pe pes) = PRTsCons (pureRTermShift c e pe) (pureRTermsShift c es pes)

pureSlotsSubst ::
    foreach (c :: Nat) (s :: RTerm) (ord :: List SlotTag) (es :: List RTerm) ->
    PureRTerm s ->
    PureSlots ord es ->
    PureSlots ord (substRTerms c s es)
pureSlotsSubst c s ord es ps pslots = case pslots of
    PSEnd -> PSEnd
    PSErased t rest -> case ord of
        _ : ord' -> PSErased t (pureSlotsSubst c s ord' es ps rest)
    PSTm pe rest -> case ord of
        _ : ord' -> case es of
            e : es' -> PSTm (pureRTermSubst c s e ps pe) (pureSlotsSubst c s ord' es' ps rest)

pureRTermSubst ::
    foreach (c :: Nat) (s :: RTerm) (e :: RTerm) ->
    PureRTerm s ->
    PureRTerm e ->
    PureRTerm (substRTerm c s e)
pureRTermSubst c _ (RVar x) ps PRTVar = case thick c x of
    Nothing -> ps
    Just _ -> PRTVar
pureRTermSubst c s (RLam b) ps (PRTLam pb) = PRTLam (pureRTermSubst (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb)
pureRTermSubst c s (RApp f a) ps (PRTApp pf pa) = PRTApp (pureRTermSubst c s f ps pf) (pureRTermSubst c s a ps pa)
pureRTermSubst c s (RBox b) ps (PRTBox pb) = PRTBox (pureRTermSubst (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb)
pureRTermSubst c s (RUnbox e) ps (PRTUnbox pe) = PRTUnbox (pureRTermSubst c s e ps pe)
pureRTermSubst c s (RCoLam b) ps (PRTCoLam pb) = PRTCoLam (pureRTermSubst (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb)
pureRTermSubst c s (RCoApp e) ps (PRTCoApp pe) = PRTCoApp (pureRTermSubst c s e ps pe)
pureRTermSubst c s (RCon _ _ ord es) ps (PRTCon pslots) = PRTCon (pureSlotsSubst c s ord es ps pslots)
pureRTermSubst c s (RCase e alts) ps (PRTCase pe pas) = PRTCase (pureRTermSubst c s e ps pe) (pureRTermsSubst c s alts ps pas)
pureRTermSubst c s (RCaseR e alts) ps (PRTCaseR pe pas) = PRTCaseR (pureRTermSubst c s e ps pe) (pureRTermsSubst c s alts ps pas)
pureRTermSubst c s (RLet e b) ps (PRTLet pe pb) =
    PRTLet (pureRTermSubst c s e ps pe) (pureRTermSubst (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb)
pureRTermSubst c s (RFix e) ps (PRTFix pe) = PRTFix (pureRTermSubst (Succ c) (shiftRTerm Zero s) e (pureRTermShift Zero s ps) pe)
pureRTermSubst _ _ RAbsurd _ PRTAbsurd = PRTAbsurd

pureRTermsSubst ::
    foreach (c :: Nat) (s :: RTerm) (es :: List RTerm) ->
    PureRTerm s ->
    PureRTerms es ->
    PureRTerms (substRTerms c s es)
pureRTermsSubst _ _ [] _ PRTsNil = PRTsNil
pureRTermsSubst c s (e : es) ps (PRTsCons pe pes) = PRTsCons (pureRTermSubst c s e ps pe) (pureRTermsSubst c s es ps pes)

pureRTermLookup :: PureRTerms alts -> Lookup alts i alt -> PureRTerm alt
pureRTermLookup PRTsNil hit = case hit of {}
pureRTermLookup (PRTsCons pa _) LHere = pa
pureRTermLookup (PRTsCons _ pas) (LThere hit) = pureRTermLookup pas hit

pureRTermApplyOrd ::
    PureRTerm alt ->
    PureSlots ord es ->
    PureRTerm (rApplyOrd ord alt es)
pureRTermApplyOrd pa PSEnd = pa
pureRTermApplyOrd pa (PSErased EraseTy rest) = pureRTermApplyOrd (PRTUnbox pa) rest
pureRTermApplyOrd pa (PSErased EraseTyK rest) = pureRTermApplyOrd (PRTUnbox pa) rest
pureRTermApplyOrd pa (PSErased EraseTyArr rest) = pureRTermApplyOrd (PRTUnbox pa) rest
pureRTermApplyOrd pa (PSErased EraseCo rest) = pureRTermApplyOrd (PRTCoApp pa) rest
pureRTermApplyOrd pa (PSTm pe rest) = pureRTermApplyOrd (PRTApp pa pe) rest

lowerArgsShift ::
    foreach (sig :: Sig) (c :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    PureSlots ord es ->
    lowerArgs sig ord (shiftRTerms c es) :~: shiftLList c (lowerArgs sig ord es)
lowerArgsShift sig c ord es ps = case ps of
    PSEnd -> Refl
    PSErased tag rest -> case ord of
        _ : ord' -> case tag of
            EraseTy -> case lowerArgsShift sig c ord' es rest of Refl -> Refl
            EraseTyK -> case lowerArgsShift sig c ord' es rest of Refl -> Refl
            EraseTyArr -> case lowerArgsShift sig c ord' es rest of Refl -> Refl
            EraseCo -> case lowerArgsShift sig c ord' es rest of Refl -> Refl
    PSTm pe rest -> case ord of
        _ : ord' -> case es of
            e : es' -> case rtermToLamShift sig c e pe of
                Refl -> case lowerArgsShift sig c ord' es' rest of Refl -> Refl

scottConShift ::
    foreach (n :: Nat) (i :: Nat) (c :: Nat) (args :: List LTerm) ->
    shiftL c (scottCon n i args) :~: scottCon n i (shiftLList c args)
scottConShift Zero _ _ _ = Refl
scottConShift (Succ n') i c args =
    case shiftLWrapLams (Succ n') c (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) of
        Refl -> case shiftLAppList (plus (Succ n') c) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl ->
                let ltIdx = leTrans (LESucc (subNatLe n' i)) (leAddR @c (Succ n'))
                 in case shiftVarLt (plus (Succ n') c) (subNat n' i) ltIdx of
                        Refl -> case shiftLNShiftLList (Succ n') c args of Refl -> Refl

-- | Scott encoding commutes with shifting on pure runtime terms.
rtermToLamShift ::
    foreach (sig :: Sig) (c :: Nat) (e :: RTerm) ->
    PureRTerm e ->
    rtermToLam sig (shiftRTerm c e) :~: shiftL c (rtermToLam sig e)
rtermToLamShift _ _ (RVar _) PRTVar = Refl
rtermToLamShift sig c (RLam b) (PRTLam pb) = case rtermToLamShift sig (Succ c) b pb of Refl -> Refl
rtermToLamShift sig c (RApp f a) (PRTApp pf pa) = case rtermToLamShift sig c f pf of
    Refl -> case rtermToLamShift sig c a pa of Refl -> Refl
rtermToLamShift sig c (RBox b) (PRTBox pb) = case rtermToLamShift sig (Succ c) b pb of Refl -> Refl
rtermToLamShift sig c (RUnbox e) (PRTUnbox pe) = case rtermToLamShift sig c e pe of Refl -> Refl
rtermToLamShift sig c (RCoLam b) (PRTCoLam pb) = case rtermToLamShift sig (Succ c) b pb of Refl -> Refl
rtermToLamShift sig c (RCoApp e) (PRTCoApp pe) = case rtermToLamShift sig c e pe of Refl -> Refl
rtermToLamShift sig c (RCon d i ord es) (PRTCon ps) = case lowerArgsShift sig c ord es ps of
    Refl -> case scottConShift (conCount sig d) i c (lowerArgs sig ord es) of Refl -> Refl
rtermToLamShift sig c (RCase e alts) (PRTCase pe pas) = case rtermToLamShift sig c e pe of
    Refl -> case rtermsToLamShift sig c alts pas of
        Refl -> case shiftLAppList c (rtermToLam sig e) (rtermsToLam sig alts) of Refl -> Refl
rtermToLamShift sig c (RCaseR e alts) (PRTCaseR pe pas) = case rtermToLamShift sig c e pe of
    Refl -> case rtermsToLamShift sig c alts pas of
        Refl -> case shiftLAppList c (rtermToLam sig e) (rtermsToLam sig alts) of Refl -> Refl
rtermToLamShift sig c (RLet e b) (PRTLet pe pb) = case rtermToLamShift sig c e pe of
    Refl -> case rtermToLamShift sig (Succ c) b pb of Refl -> Refl
rtermToLamShift sig c (RFix e) (PRTFix pe) = case rtermToLamShift sig (Succ c) e pe of Refl -> Refl
rtermToLamShift _ _ RAbsurd PRTAbsurd = Refl

rtermsToLamShift ::
    foreach (sig :: Sig) (c :: Nat) (es :: List RTerm) ->
    PureRTerms es ->
    rtermsToLam sig (shiftRTerms c es) :~: shiftLList c (rtermsToLam sig es)
rtermsToLamShift _ _ [] PRTsNil = Refl
rtermsToLamShift sig c (e : es) (PRTsCons pe pes) = case rtermToLamShift sig c e pe of
    Refl -> case rtermsToLamShift sig c es pes of Refl -> Refl

lowerArgsSubst ::
    foreach (sig :: Sig) (c :: Nat) (s :: RTerm) (ord :: List SlotTag) (es :: List RTerm) ->
    PureRTerm s ->
    PureSlots ord es ->
    lowerArgs sig ord (substRTerms c s es) :~: substLList c (rtermToLam sig s) (lowerArgs sig ord es)
lowerArgsSubst sig c s ord es ps pslots = case pslots of
    PSEnd -> Refl
    PSErased tag rest -> case ord of
        _ : ord' -> case tag of
            EraseTy -> case lowerArgsSubst sig c s ord' es ps rest of Refl -> Refl
            EraseTyK -> case lowerArgsSubst sig c s ord' es ps rest of Refl -> Refl
            EraseTyArr -> case lowerArgsSubst sig c s ord' es ps rest of Refl -> Refl
            EraseCo -> case lowerArgsSubst sig c s ord' es ps rest of Refl -> Refl
    PSTm pe rest -> case ord of
        _ : ord' -> case es of
            e : es' -> case rtermToLamSubst sig c s e ps pe of
                Refl -> case lowerArgsSubst sig c s ord' es' ps rest of Refl -> Refl

scottConSubst ::
    foreach (n :: Nat) (i :: Nat) (c :: Nat) (s :: LTerm) (args :: List LTerm) ->
    substL c s (scottCon n i args) :~: scottCon n i (substLList c s args)
scottConSubst Zero _ _ _ _ = Refl
scottConSubst (Succ n') i c s args =
    case substLWrapLams (Succ n') c s (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) of
        Refl -> case substLAppList (plus (Succ n') c) (shiftLN (Succ n') s) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl ->
                let ltIdx = leTrans (LESucc (subNatLe n' i)) (leAddR @c (Succ n'))
                 in case thickLt (plus (Succ n') c) (subNat n' i) ltIdx of
                        Refl -> case substLNShiftLNList (Succ n') c s args of Refl -> Refl

-- | Scott encoding commutes with substitution on pure runtime terms.
rtermToLamSubst ::
    foreach (sig :: Sig) (c :: Nat) (s :: RTerm) (e :: RTerm) ->
    PureRTerm s ->
    PureRTerm e ->
    rtermToLam sig (substRTerm c s e) :~: substL c (rtermToLam sig s) (rtermToLam sig e)
rtermToLamSubst _ c _ (RVar x) _ PRTVar = case thick c x of
    Nothing -> Refl
    Just _ -> Refl
rtermToLamSubst sig c s (RLam b) ps (PRTLam pb) = case rtermToLamShift sig Zero s ps of
    Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb of Refl -> Refl
rtermToLamSubst sig c s (RApp f a) ps (PRTApp pf pa) = case rtermToLamSubst sig c s f ps pf of
    Refl -> case rtermToLamSubst sig c s a ps pa of Refl -> Refl
rtermToLamSubst sig c s (RBox b) ps (PRTBox pb) = case rtermToLamShift sig Zero s ps of
    Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb of Refl -> Refl
rtermToLamSubst sig c s (RUnbox e) ps (PRTUnbox pe) = case rtermToLamSubst sig c s e ps pe of Refl -> Refl
rtermToLamSubst sig c s (RCoLam b) ps (PRTCoLam pb) = case rtermToLamShift sig Zero s ps of
    Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb of Refl -> Refl
rtermToLamSubst sig c s (RCoApp e) ps (PRTCoApp pe) = case rtermToLamSubst sig c s e ps pe of Refl -> Refl
rtermToLamSubst sig c s (RCon d i ord es) ps (PRTCon pslots) = case lowerArgsSubst sig c s ord es ps pslots of
    Refl -> case scottConSubst (conCount sig d) i c (rtermToLam sig s) (lowerArgs sig ord es) of Refl -> Refl
rtermToLamSubst sig c s (RCase e alts) ps (PRTCase pe pas) = case rtermToLamSubst sig c s e ps pe of
    Refl -> case rtermsToLamSubst sig c s alts ps pas of
        Refl -> case substLAppList c (rtermToLam sig s) (rtermToLam sig e) (rtermsToLam sig alts) of Refl -> Refl
rtermToLamSubst sig c s (RCaseR e alts) ps (PRTCaseR pe pas) = case rtermToLamSubst sig c s e ps pe of
    Refl -> case rtermsToLamSubst sig c s alts ps pas of
        Refl -> case substLAppList c (rtermToLam sig s) (rtermToLam sig e) (rtermsToLam sig alts) of Refl -> Refl
rtermToLamSubst sig c s (RLet e b) ps (PRTLet pe pb) = case rtermToLamSubst sig c s e ps pe of
    Refl -> case rtermToLamShift sig Zero s ps of
        Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb of Refl -> Refl
rtermToLamSubst sig c s (RFix e) ps (PRTFix pe) = case rtermToLamShift sig Zero s ps of
    Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) e (pureRTermShift Zero s ps) pe of Refl -> Refl
rtermToLamSubst _ _ _ RAbsurd _ PRTAbsurd = Refl

rtermsToLamSubst ::
    foreach (sig :: Sig) (c :: Nat) (s :: RTerm) (es :: List RTerm) ->
    PureRTerm s ->
    PureRTerms es ->
    rtermsToLam sig (substRTerms c s es) :~: substLList c (rtermToLam sig s) (rtermsToLam sig es)
rtermsToLamSubst _ _ _ [] _ PRTsNil = Refl
rtermsToLamSubst sig c s (e : es) ps (PRTsCons pe pes) = case rtermToLamSubst sig c s e ps pe of
    Refl -> case rtermsToLamSubst sig c s es ps pes of Refl -> Refl

-- | Applying lowered arguments to a translated alternative equals translating 'rApplyOrd'.
rtermToLamApplyOrd ::
    foreach (sig :: Sig) (ord :: List SlotTag) (alt :: RTerm) (es :: List RTerm) ->
    PureSlots ord es ->
    appList (rtermToLam sig alt) (lowerArgs sig ord es) :~: rtermToLam sig (rApplyOrd ord alt es)
rtermToLamApplyOrd sig ord alt es ps = case ps of
    PSEnd -> Refl
    PSErased tag rest -> case ord of
        _ : ord' -> case tag of
            EraseTy -> rtermToLamApplyOrd sig ord' (RUnbox alt) es rest
            EraseTyK -> rtermToLamApplyOrd sig ord' (RUnbox alt) es rest
            EraseTyArr -> rtermToLamApplyOrd sig ord' (RUnbox alt) es rest
            EraseCo -> rtermToLamApplyOrd sig ord' (RCoApp alt) es rest
    PSTm _ rest -> case ord of
        _ : ord' -> case es of
            e : es' -> rtermToLamApplyOrd sig ord' (RApp alt e) es' rest

--------------------------------------------------------------------------------
-- Part 4: Arity-safe runtime steps and Stage 1 Scott simulation
--------------------------------------------------------------------------------

-- | Pure runtime step with case-alternative count matching @conCount sig d@.
type AritySafeStep :: Sig -> RTerm -> RTerm -> Type
data AritySafeStep sig a b where
    ASBeta :: AritySafeStep sig (RApp (RLam b) e) (substRTerm Zero e b)
    ASUnbox :: AritySafeStep sig (RUnbox (RBox b)) (substRTerm Zero RAbsurd b)
    ASCoBeta :: AritySafeStep sig (RCoApp (RCoLam b)) (substRTerm Zero RAbsurd b)
    ASAppL :: AritySafeStep sig f f' -> AritySafeStep sig (RApp f e) (RApp f' e)
    ASUnboxCong :: AritySafeStep sig e e' -> AritySafeStep sig (RUnbox e) (RUnbox e')
    ASCoAppCong :: AritySafeStep sig f f' -> AritySafeStep sig (RCoApp f) (RCoApp f')
    ASCaseScrut :: AritySafeStep sig e e' -> AritySafeStep sig (RCase e alts) (RCase e' alts)
    ASCase ::
        Lookup alts i alt ->
        Len alts (conCount sig d) ->
        AritySafeStep sig (RCase (RCon d i ord es) alts) (rApplyOrd ord alt es)
    ASCaseRScrut :: AritySafeStep sig e e' -> AritySafeStep sig (RCaseR e alts) (RCaseR e' alts)
    ASCaseR ::
        Lookup alts i alt ->
        Len alts (conCount sig d) ->
        AritySafeStep sig (RCaseR (RCon d i ord es) alts) (RCoApp (rApplyOrd ord alt es))
    ASLet :: AritySafeStep sig (RLet e b) (substRTerm Zero e b)
    ASFix :: AritySafeStep sig (RFix e) (substRTerm Zero (RFix e) e)

aritySafeStepTarget :: foreach (a :: RTerm) -> AritySafeStep sig a b -> Is b
aritySafeStepTarget (RApp (RLam b) e) ASBeta = Is (substRTerm Zero e b)
aritySafeStepTarget (RUnbox (RBox b)) ASUnbox = Is (substRTerm Zero RAbsurd b)
aritySafeStepTarget (RCoApp (RCoLam b)) ASCoBeta = Is (substRTerm Zero RAbsurd b)
aritySafeStepTarget (RApp f e) (ASAppL st) = case aritySafeStepTarget f st of Is f' -> Is (RApp f' e)
aritySafeStepTarget (RUnbox e) (ASUnboxCong st) = case aritySafeStepTarget e st of Is e' -> Is (RUnbox e')
aritySafeStepTarget (RCoApp f) (ASCoAppCong st) = case aritySafeStepTarget f st of Is f' -> Is (RCoApp f')
aritySafeStepTarget (RCase e alts) (ASCaseScrut st) = case aritySafeStepTarget e st of Is e' -> Is (RCase e' alts)
aritySafeStepTarget (RCase (RCon _ _ ord es) alts) (ASCase hit _) = case lookupAlt alts hit of
    Is alt -> Is (rApplyOrd ord alt es)
aritySafeStepTarget (RCaseR e alts) (ASCaseRScrut st) = case aritySafeStepTarget e st of Is e' -> Is (RCaseR e' alts)
aritySafeStepTarget (RCaseR (RCon _ _ ord es) alts) (ASCaseR hit _) = case lookupAlt alts hit of
    Is alt -> Is (RCoApp (rApplyOrd ord alt es))
aritySafeStepTarget (RLet e b) ASLet = Is (substRTerm Zero e b)
aritySafeStepTarget (RFix e) ASFix = Is (substRTerm Zero (RFix e) e)

-- | Pure runtime steps preserve 'PureRTerm'.
aritySafeStepPure :: foreach (a :: RTerm) -> PureRTerm a -> AritySafeStep sig a b -> PureRTerm b
aritySafeStepPure (RApp (RLam b) e) (PRTApp (PRTLam pb) pe) ASBeta = pureRTermSubst Zero e b pe pb
aritySafeStepPure (RUnbox (RBox b)) (PRTUnbox (PRTBox pb)) ASUnbox = pureRTermSubst Zero RAbsurd b PRTAbsurd pb
aritySafeStepPure (RCoApp (RCoLam b)) (PRTCoApp (PRTCoLam pb)) ASCoBeta = pureRTermSubst Zero RAbsurd b PRTAbsurd pb
aritySafeStepPure (RApp f _) (PRTApp pf pa) (ASAppL st) = PRTApp (aritySafeStepPure f pf st) pa
aritySafeStepPure (RUnbox e) (PRTUnbox pe) (ASUnboxCong st) = PRTUnbox (aritySafeStepPure e pe st)
aritySafeStepPure (RCoApp f) (PRTCoApp pf) (ASCoAppCong st) = PRTCoApp (aritySafeStepPure f pf st)
aritySafeStepPure (RCase e _) (PRTCase pe pas) (ASCaseScrut st) = PRTCase (aritySafeStepPure e pe st) pas
aritySafeStepPure (RCase (RCon _ _ _ _) _) (PRTCase (PRTCon pslots) pas) (ASCase hit _) =
    pureRTermApplyOrd (pureRTermLookup pas hit) pslots
aritySafeStepPure (RCaseR e _) (PRTCaseR pe pas) (ASCaseRScrut st) = PRTCaseR (aritySafeStepPure e pe st) pas
aritySafeStepPure (RCaseR (RCon _ _ _ _) _) (PRTCaseR (PRTCon pslots) pas) (ASCaseR hit _) =
    PRTCoApp (pureRTermApplyOrd (pureRTermLookup pas hit) pslots)
aritySafeStepPure (RLet e b) (PRTLet pe pb) ASLet = pureRTermSubst Zero e b pe pb
aritySafeStepPure (RFix e) (PRTFix pe) ASFix = pureRTermSubst Zero (RFix e) e (PRTFix pe) pe

rtermsToLamLen :: foreach (sig :: Sig) (xs :: List RTerm) -> Len xs n -> Len (rtermsToLam sig xs) n
rtermsToLamLen _ [] LenNil = LenNil
rtermsToLamLen sig (x : xs) (LenCons len) = LenCons (rtermsToLamLen sig xs len)

rtermsToLamLookup ::
    foreach (sig :: Sig) (xs :: List RTerm) ->
    Lookup xs i x ->
    Lookup (rtermsToLam sig xs) i (rtermToLam sig x)
rtermsToLamLookup _ (x : xs) LHere = LHere
rtermsToLamLookup sig (x : xs) (LThere hit) = LThere (rtermsToLamLookup sig xs hit)

scottCaseSim ::
    foreach (n :: Nat) (i :: Nat) (args :: List LTerm) (alts :: List LTerm) (alt :: LTerm) ->
    Len alts n ->
    Lookup alts i alt ->
    LamStepsTo (appList (scottCon n i args) alts) (appList alt args)
scottCaseSim Zero _ _ _ _ LenNil hit = case hit of {}
scottCaseSim (Succ n') i args alts alt len hit =
    case appWrapLams (Succ n') (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) alts len of
        steps -> case psubstLAppList Zero (revL alts) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl -> case lookupRevL alts n' i alt len hit of
                Refl -> case psubstLShiftLNList (revL alts) (Succ n') args (revLen alts (Succ n') len) of
                    Refl -> steps
  where
    revAccLen ::
        foreach (xs :: List LTerm) (acc :: List LTerm) (m :: Nat) (k :: Nat) ->
        Len xs m ->
        Len acc k ->
        Len (revAccL xs acc) (plus m k)
    revAccLen [] _ Zero _ LenNil lAcc = lAcc
    revAccLen (x : xs) acc (Succ m) k (LenCons lXs) lAcc =
        case plusSucc m k of
            Refl -> revAccLen xs (x : acc) m (Succ k) lXs (LenCons lAcc)

    revLen :: foreach (xs :: List LTerm) (m :: Nat) -> Len xs m -> Len (revL xs) m
    revLen xs m lenXs = case plusZero m of
        Refl -> revAccLen xs [] m Zero lenXs LenNil

-- | Stage 1 single-step simulation: every pure arity-safe runtime step simulates in 'LamStepsTo'.
scottStep ::
    foreach (sig :: Sig) (a :: RTerm) (b :: RTerm) ->
    PureRTerm a ->
    AritySafeStep sig a b ->
    LamStepsTo (rtermToLam sig a) (rtermToLam sig b)
scottStep sig a b pa st = case st of
    ASBeta -> case a of
        RApp (RLam body) arg -> case pa of
            PRTApp (PRTLam pbody) parg -> case rtermToLamSubst sig Zero arg body parg pbody of
                Refl -> starSingle LBeta
    ASUnbox -> case a of
        RUnbox (RBox body) -> case pa of
            PRTUnbox (PRTBox pbody) -> case rtermToLamSubst sig Zero RAbsurd body PRTAbsurd pbody of
                Refl -> starSingle LBeta
    ASCoBeta -> case a of
        RCoApp (RCoLam body) -> case pa of
            PRTCoApp (PRTCoLam pbody) -> case rtermToLamSubst sig Zero RAbsurd body PRTAbsurd pbody of
                Refl -> starSingle LBeta
    ASAppL stF -> case a of
        RApp f _ -> case b of
            RApp f' _ -> case pa of
                PRTApp pf _ -> lamStepsAppL (scottStep sig f f' pf stF)
    ASUnboxCong stE -> case a of
        RUnbox e -> case b of
            RUnbox e' -> case pa of
                PRTUnbox pe -> lamStepsAppL (scottStep sig e e' pe stE)
    ASCoAppCong stE -> case a of
        RCoApp e -> case b of
            RCoApp e' -> case pa of
                PRTCoApp pe -> lamStepsAppL (scottStep sig e e' pe stE)
    ASCaseScrut stE -> case a of
        RCase e alts -> case b of
            RCase e' _ -> case pa of
                PRTCase pe _ -> lamStepsAppList (rtermsToLam sig alts) (scottStep sig e e' pe stE)
    ASCase hit len -> case a of
        RCase (RCon d i ord es) alts -> case pa of
            PRTCase (PRTCon pslots) _ -> case lookupAlt alts hit of
                Is alt -> case rtermToLamApplyOrd sig ord alt es pslots of
                    Refl ->
                        scottCaseSim
                            (conCount sig d)
                            i
                            (lowerArgs sig ord es)
                            (rtermsToLam sig alts)
                            (rtermToLam sig alt)
                            (rtermsToLamLen sig alts len)
                            (rtermsToLamLookup sig alts hit)
    ASCaseRScrut stE -> case a of
        RCaseR e alts -> case b of
            RCaseR e' _ -> case pa of
                PRTCaseR pe _ -> lamStepsAppL (lamStepsAppList (rtermsToLam sig alts) (scottStep sig e e' pe stE))
    ASCaseR hit len -> case a of
        RCaseR (RCon d i ord es) alts -> case pa of
            PRTCaseR (PRTCon pslots) _ -> case lookupAlt alts hit of
                Is alt -> case rtermToLamApplyOrd sig ord alt es pslots of
                    Refl ->
                        lamStepsAppL
                            ( scottCaseSim
                                (conCount sig d)
                                i
                                (lowerArgs sig ord es)
                                (rtermsToLam sig alts)
                                (rtermToLam sig alt)
                                (rtermsToLamLen sig alts len)
                                (rtermsToLamLookup sig alts hit)
                            )
    ASLet -> case a of
        RLet e body -> case pa of
            PRTLet pe pbody -> case rtermToLamSubst sig Zero e body pe pbody of
                Refl -> starSingle LBeta
    ASFix -> case a of
        RFix body -> case pa of
            PRTFix pbody -> case rtermToLamSubst sig Zero (RFix body) body (PRTFix pbody) pbody of
                Refl -> StarStep LFix (starSingle LBeta)

-- | Stage 1 multi-step simulation over pure arity-safe runtime steps.
scottSteps ::
    foreach (sig :: Sig) (a :: RTerm) (b :: RTerm) ->
    PureRTerm a ->
    Star (AritySafeStep sig) a b ->
    LamStepsTo (rtermToLam sig a) (rtermToLam sig b)
scottSteps _ _ _ _ StarRefl = StarRefl
scottSteps sig a b pa (StarStep st rest) = case aritySafeStepTarget a st of
    Is mid -> starTrans (scottStep sig a mid pa st) (scottSteps sig mid b (aritySafeStepPure a pa st) rest)

--------------------------------------------------------------------------------
-- Part 5: Lifting typed Dependent Core steps to arity-safe steps and LamStepsTo
--------------------------------------------------------------------------------

tConSpineAccKArgsLocal ::
    forall sig g f ts ks env acc.
    KArgs sig g ts ks env ->
    tConSpineAcc (applyTyArgs f ts) acc :~: tConSpineAcc f (appendTys ts acc)
tConSpineAccKArgsLocal KArgsNil = Refl
tConSpineAccKArgsLocal (KArgsCons (_ :: HasKind sig g t kt) rest) =
    tConSpineAccKArgsLocal @_ @_ @(TApp f t) @_ @_ @_ @acc rest

appendTysNilKArgsLocal ::
    forall sig g ts ks env.
    KArgs sig g ts ks env ->
    appendTys ts [] :~: ts
appendTysNilKArgsLocal KArgsNil = Refl
appendTysNilKArgsLocal (KArgsCons _ rest) = case appendTysNilKArgsLocal rest of Refl -> Refl

tConAppHeadEqKArgs ::
    forall sig g d2 decl ts2 ks2 env2.
    foreach (d1 :: Nat) (ts1 :: List Ty) ->
    Lookup sig d2 decl ->
    KArgs sig g ts2 ks2 env2 ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    d1 :~: d2
tConAppHeadEqKArgs d1 ts1 _ ka2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineAccKArgsLocal @_ @_ @(TCon d2) @_ @_ @_ @[] ka2 of
        Refl -> case appendTysNilKArgsLocal ka2 of
            Refl -> case eq of
                Refl -> Refl

pureSlotsReady :: PureSlots ord es -> FieldsReady RLit ord es
pureSlotsReady PSEnd = ReadyEnd
pureSlotsReady (PSErased t rest) = ReadyErased t (pureSlotsReady rest)
pureSlotsReady (PSTm _ rest) = ReadyLazy LazyTm (pureSlotsReady rest)

irrelSubstAltsLocal ::
    forall sig g q cs ts r.
    foreach (c :: Nat) (s :: RTerm) (alts :: List Expr) ->
    AtIrrel g c ->
    AltsOk sig g q alts cs ts r ->
    substRTerms c s (eraseTerms alts) :~: substRTerms c RAbsurd (eraseTerms alts)
irrelSubstAltsLocal _ _ [] _ AltsNil = Refl
irrelSubstAltsLocal c s (a : as) ai (AltsCons _ da rest) =
    case irrelSubst c s a ai da of
        Refl -> case irrelSubstAltsLocal c s as ai rest of Refl -> Refl

eraseObservedArmsLocal ::
    forall sig g q k a cs ts r.
    foreach (w :: Ty) (suspended :: Expr) (arms :: List Expr) ->
    AltsOk sig (ETerm a : EType k : g) q arms cs ts r ->
    eraseTerms (substEs Zero (termRepl suspended) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
        :~: substRTerms Zero (eraseTerm suspended) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))
eraseObservedArmsLocal _ _ [] AltsNil = Refl
eraseObservedArmsLocal w s (e : es) (AltsCons _ d ds) = case eraseOpenPack w s e d of
    RSLet -> case eraseObservedArmsLocal w s es ds of Refl -> Refl

lookupDeclConCount ::
    foreach (sig :: Sig) (d :: Nat) ->
    LookupAlg sig d ks cs ->
    conCount sig (Succ d) :~: conListLen cs
lookupDeclConCount [] _ (LookupAlg hit _) = case hit of {}
lookupDeclConCount (MkDecl _ _ : _) Zero (LookupAlg LHere AlgInd) = Refl
lookupDeclConCount (MkCoDecl _ _ : _) Zero (LookupAlg LHere AlgCo) = Refl
lookupDeclConCount (MkNewDecl _ _ : _) Zero (LookupAlg LHere alg) = case alg of {}
lookupDeclConCount (MkFamilyDecl _ _ _ : _) Zero (LookupAlg LHere alg) = case alg of {}
lookupDeclConCount (_ : ds) (Succ d) (LookupAlg (LThere hit) alg) = lookupDeclConCount ds d (LookupAlg hit alg)

altsOkLen ::
    foreach (alts :: List Expr) (cs :: List Con) ->
    AltsOk sig g q alts cs ts r ->
    Len (eraseTerms alts) (conListLen cs)
altsOkLen [] [] AltsNil = LenNil
altsOkLen (_ : alts) (MkCon _ : cs) (AltsCons _ _ rest) = LenCons (altsOkLen alts cs rest)

altsROkLen ::
    foreach (alts :: List Expr) (cs :: List Con) ->
    AltsROk sig g q alts cs ts ix d j r ->
    Len (eraseTerms alts) (conListLen cs)
altsROkLen [] [] AltsRNil = LenNil
altsROkLen (_ : alts) (MkCon _ : cs) (AltsRCons _ _ _ rest) = LenCons (altsROkLen alts cs rest)

-- | Lift a single typed 'Step' on a pure expression into an optional 'AritySafeStep'.
typedStepToAritySafe ::
    forall g a e'.
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig g e a ->
    PureRTerm (eraseTerm e) ->
    Step sig g e e' ->
    OptStep (AritySafeStep sig) (eraseTerm e) (eraseTerm e')
typedStepToAritySafe sig e d pe st = case st of
    SIntAddLeft _ -> case pe of {}
    SIntAddRight _ -> case pe of {}
    SIntAddValues -> case pe of {}
    SCastSolo -> OptZero
    SCaseSoloScrut s -> case e of
        ECaseSolo producer _ -> case pe of
            PRTApp pp _ -> case d of
                TyCaseSolo _ dp _ _ -> case typedStepToAritySafe sig producer dp pp s of
                    OptZero -> OptZero
                    OptOne rs -> OptOne (ASAppL rs)
    SCaseSolo -> case er of
        OptZero -> OptZero
        OptOne RSBeta -> OptOne ASBeta
        OptOne (RSAppL stBad) -> case rValueNoStep RVLam stBad of {}
    SCaseSoloCast _ -> case er of
        OptZero -> OptZero
        OptOne RSBeta -> OptOne ASBeta
        OptOne (RSAppL stBad) -> case rValueNoStep RVLam stBad of {}
    SConField _ -> case er of
        OptZero -> OptZero
        OptOne (RSConField fstep) -> case pe of
            PRTCon pslots -> pureSlotsNoFieldStep pslots fstep
    SAppL st' -> case e of
        EApp f _ -> case pe of
            PRTApp pf _ -> case d of
                TyApp df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASAppL s)
                TyAppR df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASAppL s)
    STAppL st' -> case e of
        ETApp e0 _ -> case pe of
            PRTUnbox pe0 -> case d of
                TyTApp de0 _ -> case typedStepToAritySafe sig e0 de0 pe0 st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASUnboxCong s)
    SCoAppL st' -> case e of
        ECoApp f _ -> case pe of
            PRTCoApp pf -> case d of
                TyCoApp df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong s)
    SCoAppLR st' -> case e of
        ECoAppR f _ -> case pe of
            PRTCoApp pf -> case d of
                TyCoAppR df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong s)
    SCastCong _ st' -> case e of
        ECast e0 _ -> case d of
            TyCast de0 _ _ -> typedStepToAritySafe sig e0 de0 pe st'
            TyCastPrim de0 _ -> typedStepToAritySafe sig e0 de0 pe st'
            TyCastSolo de0 _ _ -> typedStepToAritySafe sig e0 de0 pe st'
    SCastRCong _ st' -> case e of
        ECastR e0 _ -> case d of
            TyCastR de0 _ _ -> typedStepToAritySafe sig e0 de0 pe st'
            TyCastRPrim de0 _ -> typedStepToAritySafe sig e0 de0 pe st'
            TyCastRSolo de0 _ _ -> typedStepToAritySafe sig e0 de0 pe st'
    SSubMultCong _ st' -> case e of
        ESubMult e0 _ -> case d of
            TySubMult de0 _ -> typedStepToAritySafe sig e0 de0 pe st'
    SPackCong st' -> case e of
        EPack _ _ payload -> case d of
            TyPack _ _ dp -> typedStepToAritySafe sig payload dp pe st'
    SSuspendScrut st' -> case e of
        EPrivateField _ _ cur -> case d of
            TyPrivateField _ _ _ dq _ -> typedStepToAritySafe sig cur dq pe st'
    SObservedFieldScrut st' -> case e of
        EObservedField _ cur _ -> case d of
            TyObservedField _ dq _ _ -> typedStepToAritySafe sig cur dq pe st'
    SObservedScrut st' -> case e of
        EObservedCase _ _ cur _ _ -> case pe of
            PRTCase pcur _ -> case d of
                TyObservedCase _ _ _ _ dq _ _ _ _ _ -> case typedStepToAritySafe sig cur dq pcur st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SNestedScrut st' -> case e of
        EUnpackNested _ pkg _ _ -> case pe of
            PRTCase ppkg _ -> case d of
                TyUnpackNested _ _ _ dp _ _ _ _ -> case typedStepToAritySafe sig pkg dp ppkg st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SOpenCaseScrut st' -> case e of
        EUnpackCase _ pkg _ _ -> case pe of
            PRTCase ppkg _ -> case d of
                TyUnpackCase _ _ _ dp _ _ _ _ -> case typedStepToAritySafe sig pkg dp ppkg st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SCaseMatchScrut st' -> case e of
        ECaseMatch e0 _ _ _ -> case pe of
            PRTCase pe0 _ -> case d of
                TyCaseMatch de0 _ _ _ -> case typedStepToAritySafe sig e0 de0 pe0 st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SCaseMatchM -> OptOne (ASCase LHere (LenCons (LenCons LenNil)))
    SCaseMatchCastM -> OptOne (ASCase LHere (LenCons (LenCons LenNil)))
    SCaseMatchU -> OptOne (ASCase (LThere LHere) (LenCons (LenCons LenNil)))
    SCaseMatchCastU -> OptOne (ASCase (LThere LHere) (LenCons (LenCons LenNil)))
    SCaseLitScrut _ -> case pe of {}
    SLitCase -> case pe of {}
    SLitCaseCast _ -> case pe of {}
    SCaseScrut st' -> case e of
        ECase _ e0 _ _ -> case pe of
            PRTCase pe0 _ -> case d of
                TyCase _ de0 _ _ _ _ -> case typedStepToAritySafe sig e0 de0 pe0 st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SCase _ _ -> case er of
        OptZero -> OptZero
        OptOne rs -> case e of
            ECase _ scrut _ alts -> case scrut of
                ECon d1 _ ts1 _ _ _ _ -> case pe of
                    PRTCase (PRTCon pslots) _ -> case d of
                        TyCase _ (TyCon ld1@(LookupAlg ld1' alg1) _ _ _) ld2@(LookupAlg ld2' _) ka2 _ altsOk ->
                            case tConAppHeadEqKArgs d1 ts1 ld2' ka2 Refl of
                                Refl -> case lookupAlgUnique ld1 ld2 of
                                    AlgEq Refl Refl -> case alg1 of
                                        AlgInd -> case lookupVal sig ld1' of
                                            Is (MkDecl _ cs1) -> case lookupDeclConCount sig d1 ld1 of
                                                Refl -> case rs of
                                                    RSCase _ hit -> OptOne (ASCase hit (altsOkLen alts cs1 altsOk))
                                                    RSCaseScrut stBad -> case rValueNoStep (RVCon (pureSlotsReady pslots)) stBad of {}
                                        AlgCo -> case lookupVal sig ld1' of
                                            Is (MkCoDecl _ cs1) -> case lookupDeclConCount sig d1 ld1 of
                                                Refl -> case rs of
                                                    RSCase _ hit -> OptOne (ASCase hit (altsOkLen alts cs1 altsOk))
                                                    RSCaseScrut stBad -> case rValueNoStep (RVCon (pureSlotsReady pslots)) stBad of {}
    SCaseRScrut st' -> case e of
        ECaseR _ _ e0 _ _ _ -> case pe of
            PRTCaseR pe0 _ -> case d of
                TyCaseR _ de0 _ _ _ _ _ _ -> case typedStepToAritySafe sig e0 de0 pe0 st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseRScrut s)
    SCaseR _ _ -> case er of
        OptOne rs -> case e of
            ECaseR _ _ scrut _ _ alts -> case scrut of
                ECon d1 _ ts1 _ _ _ _ -> case pe of
                    PRTCaseR _ _ -> case d of
                        TyCaseR _ (TyCon ld1@(LookupAlg ld1' alg1) _ _ _) _ _ ld2@(LookupAlg ld2' _) ka2 _ altsROk ->
                            case tConAppHeadEqKArgs d1 ts1 ld2' ka2 Refl of
                                Refl -> case lookupAlgUnique ld1 ld2 of
                                    AlgEq Refl Refl -> case alg1 of
                                        AlgInd -> case lookupVal sig ld1' of
                                            Is (MkDecl _ cs1) -> case lookupDeclConCount sig d1 ld1 of
                                                Refl -> case rs of
                                                    RSCaseR _ hit -> OptOne (ASCaseR hit (altsROkLen alts cs1 altsROk))
                                        AlgCo -> case lookupVal sig ld1' of
                                            Is (MkCoDecl _ cs1) -> case lookupDeclConCount sig d1 ld1 of
                                                Refl -> case rs of
                                                    RSCaseR _ hit -> OptOne (ASCaseR hit (altsROkLen alts cs1 altsROk))
    SBeta -> case er of
        OptZero -> OptZero
        OptOne RSBeta -> OptOne ASBeta
        OptOne (RSAppL stBad) -> case rValueNoStep RVLam stBad of {}
    SBetaR -> case er of
        OptZero -> OptZero
        OptOne RSBeta -> OptOne ASBeta
        OptOne (RSAppL stBad) -> case rValueNoStep RVLam stBad of {}
    STBeta -> case er of
        OptZero -> OptZero
        OptOne RSUnbox -> OptOne ASUnbox
        OptOne (RSUnboxCong stBad) -> case rValueNoStep RVBox stBad of {}
    SCoBeta -> case er of
        OptZero -> OptZero
        OptOne RSCoBeta -> OptOne ASCoBeta
        OptOne (RSCoAppCong stBad) -> case rValueNoStep RVCoLam stBad of {}
    SCoBetaR -> case er of
        OptZero -> OptZero
        OptOne RSCoBeta -> OptOne ASCoBeta
        OptOne (RSCoAppCong stBad) -> case rValueNoStep RVCoLam stBad of {}
    SSizeOrdBeta -> case er of
        OptZero -> OptZero
        OptOne RSCoBeta -> OptOne ASCoBeta
        OptOne (RSCoAppCong stBad) -> case rValueNoStep RVCoLam stBad of {}
    SSizeSubBeta -> case er of
        OptZero -> OptZero
        OptOne RSCoBeta -> OptOne ASCoBeta
        OptOne (RSCoAppCong stBad) -> case rValueNoStep RVCoLam stBad of {}
    SSizeOrdAppL st' -> case e of
        ESizeOrdApp f _ -> case pe of
            PRTCoApp pf -> case d of
                TySizeOrdApp df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong s)
    SSizeSubAppL st' -> case e of
        ESizeSubApp f _ -> case pe of
            PRTCoApp pf -> case d of
                TySizeSubApp df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong s)
    SForceCong st' -> case e of
        EForce _ _ f -> case pe of
            PRTCoApp (PRTUnbox (PRTUnbox pf)) -> case d of
                TyForce df _ _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong (ASUnboxCong (ASUnboxCong s)))
    SForceBeta -> case e of
        EForce _ _ (EDelay _ _ _ body) -> case substShiftRTerm Zero RAbsurd (eraseTerm body) of
            Refl -> OptOne (ASCoAppCong (ASUnboxCong ASUnbox))
    SForceSubDelay _ -> OptZero
    SPushRAppCS _ -> OptZero
    SCoerceSizeRefl -> OptZero
    SCoerceSizeTrans -> OptZero
    SCoerceSizeCast -> OptZero
    SCoerceSizeAppFun _ -> OptZero
    SCoerceSizeCong _ st' -> case e of
        ECoerceSize e0 _ -> case d of
            TyCoerceSize de0 _ -> typedStepToAritySafe sig e0 de0 pe st'
    SCastSize0 -> OptZero
    SCastSizeUp -> OptZero
    SCastSizeMax -> OptZero
    SCastSizeFin -> OptZero
    SCastSizeInfty -> OptZero
    SCastDelay -> OptZero
    SCastCoerceSize _ _ -> OptZero
    SPushRSizeOrdAppLt _ -> OptZero
    SPushRSizeOrdAppLe _ -> OptZero
    SPushRSizeSubApp _ -> OptZero
    SPushRForce _ _ -> OptZero
    SLet -> case er of
        OptZero -> OptZero
        OptOne RSLet -> OptOne ASLet
    SFix -> case er of
        OptZero -> OptZero
        OptOne RSFix -> OptOne ASFix
    SUnpack _ -> case er of
        OptZero -> OptZero
        OptOne RSLet -> OptOne ASLet
    SUnpackPack -> case er of
        OptZero -> OptZero
        OptOne RSLet -> OptOne ASLet
    SCastLam _ -> OptZero
    SCastMatch -> OptZero
    SCastMultOne -> OptZero
    SCastMultMany -> OptZero
    SCastMultMul -> OptZero
    SCastLit -> OptZero
    SCastPack _ -> OptZero
    SCastSubMult _ _ -> OptZero
    SCastCon _ _ _ -> OptZero
    SCastTrans -> OptZero
    SCastNomR -> OptZero
    SCastRNom -> OptZero
    SCastRTrans -> OptZero
    SSubMultRefl -> OptZero
    SSubMultTrans -> OptZero
    SSubMultAppOne _ -> OptZero
    SSubMultAppArr _ -> OptZero
    SSubMultTApp _ -> OptZero
    SSubMultAppPi _ -> OptZero
    SPushRApp -> OptZero
    SPushRAppR -> OptZero
    SPushRAppSM _ _ -> OptZero
    SPushRTApp _ -> OptZero
    SPushRTAppK _ -> OptZero
    SPushRTAppArr _ _ -> OptZero
    SPushRTAppSM _ _ -> OptZero
    SPushRTAppKSM _ _ -> OptZero
    SPushRTAppArrSM _ _ _ -> OptZero
    SPushRCoApp -> OptZero
    SPushRCoAppR -> OptZero
    SObservedFieldPack _ -> OptZero
    SObservedFieldCast _ _ -> OptZero
    SSuspendPack _ _ -> OptZero
    SSuspendCast _ _ _ -> OptZero
    SPush _ _ _ _ _ -> case pe of
        PRTCon pslots -> case er of
            OptZero -> OptZero
            OptOne rsBad -> case rValueNoStep (RVCon (pureSlotsReady pslots)) rsBad of {}
    SPushRCon _ _ _ -> case pe of
        PRTCon pslots -> case er of
            OptZero -> OptZero
            OptOne rsBad -> case rValueNoStep (RVCon (pureSlotsReady pslots)) rsBad of {}
    SObservedPack _ -> case e of
        EObservedCase schema orig cur _ arms -> case cur of
            EPack _ w _ -> case d of
                TyObservedCase _ _ _ _ _ _ _ _ _ da -> case eraseObservedArmsLocal w (EObservedField schema orig cur) arms da of
                    Refl -> OptZero
    SObservedCast _ _ -> case e of
        EObservedCase schema orig cur _ arms -> case schema of
            TExists _ k2 b2 -> case cur of
                ECastR pk gamma -> case pk of
                    EPack ty1 w field -> case ty1 of
                        TExists f k1 b1 -> case d of
                            TyObservedCase _ _ _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 b2 w field gamma of
                                Is2 w2 _ -> case eraseObservedArmsLocal w2 (EObservedField schema orig cur) arms da of
                                    Refl -> OptZero
    SNestedPack _ -> case e of
        EUnpackNested _ cur _ arms -> case cur of
            EPack _ w _ -> case d of
                TyUnpackNested _ _ _ _ _ _ _ da ->
                    let rep = shiftRepl Zero (typeRepl w)
                     in case eraseSubstEs (Succ Zero) rep arms of
                            Refl -> case irrelSubstAltsLocal (Succ Zero) (eraseTerm (replE rep)) arms (AtIrrelType (EThere EHere)) da of
                                Refl -> OptZero
    SNestedCast _ _ -> case e of
        EUnpackNested ty2 cur _ arms -> case ty2 of
            TExists _ k2 inner -> case cur of
                ECastR pk co -> case pk of
                    EPack ty1 w field -> case ty1 of
                        TExists f k1 b1 -> case d of
                            TyUnpackNested _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 inner w field co of
                                Is2 w2 _ ->
                                    let rep = shiftRepl Zero (typeRepl w2)
                                     in case eraseSubstEs (Succ Zero) rep arms of
                                            Refl -> case irrelSubstAltsLocal (Succ Zero) (eraseTerm (replE rep)) arms (AtIrrelType (EThere EHere)) da of
                                                Refl -> OptZero
    SOpenCasePack _ -> case e of
        EUnpackCase _ cur _ arms -> case cur of
            EPack _ w _ -> case d of
                TyUnpackCase _ _ _ _ _ _ _ da -> case eraseSubstEs Zero (typeRepl w) arms of
                    Refl -> case irrelSubstAltsLocal Zero (eraseTerm (unreflect w)) arms (AtIrrelType EHere) da of
                        Refl -> OptZero
    SOpenCaseCast _ _ -> case e of
        EUnpackCase ty2 cur _ arms -> case ty2 of
            TExists _ k2 b2 -> case cur of
                ECastR pk co -> case pk of
                    EPack ty1 w payload -> case ty1 of
                        TExists f k1 b1 -> case d of
                            TyUnpackCase _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 b2 w payload co of
                                Is2 w2 _ -> case eraseSubstEs Zero (typeRepl w2) arms of
                                    Refl -> case irrelSubstAltsLocal Zero (eraseTerm (unreflect w2)) arms (AtIrrelType EHere) da of
                                        Refl -> OptZero
  where
    er = eraseStep sig e d st

-- | Multi-step lifting of typed 'StepsTo' on a pure expression into 'Star (AritySafeStep sig)'.
typedStepsToAritySafe ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (e' :: Expr) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig [] e e' ->
    Star (AritySafeStep sig) (eraseTerm e) (eraseTerm e')
typedStepsToAritySafe _ _ _ _ _ _ StarRefl = StarRefl
typedStepsToAritySafe sig ws e e' d pe (StarStep st rest) = case stepTarget sig [] e st of
    Is e1 ->
        let d1 = preserve sig ws e d st
         in case typedStepToAritySafe sig e d pe st of
                OptZero -> typedStepsToAritySafe sig ws e1 e' d1 pe rest
                OptOne as -> StarStep as (typedStepsToAritySafe sig ws e1 e' d1 (aritySafeStepPure (eraseTerm e) pe as) rest)

-- | End-to-end Stage 1 simulation: typed 'StepsTo' on a pure closed expression simulates in 'LamStepsTo'.
typedStepsToLam ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (e' :: Expr) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig [] e e' ->
    LamStepsTo (rtermToLam sig (eraseTerm e)) (rtermToLam sig (eraseTerm e'))
typedStepsToLam sig ws e e' d pe steps =
    scottSteps sig (eraseTerm e) (eraseTerm e') pe (typedStepsToAritySafe sig ws e e' d pe steps)

--------------------------------------------------------------------------------
-- Part 6: Observable Scott constructor probing
--------------------------------------------------------------------------------

-- | Length of @probeListL k n@ is @n@.
probeListLLen :: foreach (k :: Nat) (n :: Nat) -> Len (probeListL k n) n
probeListLLen _ Zero = LenNil
probeListLLen k (Succ n) = LenCons (probeListLLen (Succ k) n)

-- | Index @i < n@ of @probeListL k n@ is @LProbe (plus k i)@.
probeListLLookup ::
    foreach (k :: Nat) (n :: Nat) (i :: Nat) ->
    LTNat i n ->
    Lookup (probeListL k n) i (LProbe (plus k i))
probeListLLookup _ Zero _ lt = case lt of {}
probeListLLookup k (Succ _) Zero _ = case plusZero k of Refl -> LHere
probeListLLookup k (Succ n) (Succ i) (LESucc lt) =
    case plusSucc k i of
        Refl -> LThere (probeListLLookup (Succ k) n i lt)

-- | Probing a Scott constructor with @n@ probes exposes @LProbe i@ applied to its lowered fields.
scottConArgsProbe ::
    foreach (n' :: Nat) (i :: Nat) (args :: List LTerm) ->
    LTNat i (Succ n') ->
    LamStepsTo (appProbesL (scottCon (Succ n') i args) (Succ n')) (appList (LProbe i) args)
scottConArgsProbe n' i args lt =
    scottCaseSim
        (Succ n')
        i
        args
        (probeListL Zero (Succ n'))
        (LProbe i)
        (probeListLLen Zero (Succ n'))
        (probeListLLookup Zero (Succ n') i lt)

-- | Probing a nullary Scott constructor with @n@ probes reduces directly to @LProbe i@.
scottConProbe ::
    foreach (n' :: Nat) (i :: Nat) ->
    LTNat i (Succ n') ->
    LamStepsTo (appProbesL (scottCon (Succ n') i []) (Succ n')) (LProbe i)
scottConProbe n' i lt = scottConArgsProbe n' i [] lt
