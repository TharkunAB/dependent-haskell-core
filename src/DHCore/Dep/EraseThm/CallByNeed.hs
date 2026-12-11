{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-need operational semantics and soundness/progress adequacy core
for type-erased runtime terms ('RTerm').

Following Ariola & Felleisen (1997) and Maraist, Odersky & Wadler (1998),
shared heap bindings are represented directly by 'RLet' inside 'RTerm'.
Function application ('NBeta') and fixpoint unfolding ('NFix') allocate
shared 'RLet' bindings instead of duplicating unevaluated arguments;
demanded heap variables are forced in place ('NForce') and dereferenced only
after reaching a value ('NDeref'), with administrative 'RLet' floating
('NLift*') keeping values exposed.

This module proves (100% total):

  * 'flatten', 'flattenAnswer', and 'answerSameHead': eliminating shared
    'RLet' bindings maps every call-by-need 'Answer' to a call-by-name
    'RValue' with the exact same observable head ('SameHead').
  * 'ParR': parallel reduction on 'RTerm', closed under shifting
    ('parRShift') and parallel substitution ('parRSubst'), containing
    single-step 'RStep' ('rStepParR').
  * 'needSoundPar', 'needSoundStar', and 'needSound': every call-by-need
    reduction sequence simulates under 'Star ParR' and preserves observable
    heads against call-by-name erasure.
  * 'needProgress': whenever the flattened call-by-name term can take an
    'RStep', the call-by-need term is never stuck and takes a 'NeedStep'.
-}
module DHCore.Dep.EraseThm.CallByNeed (
    shiftN (..),
    substShiftRTerm,
    shiftSubstRTerm0,
    flatten (..),
    flattenList (..),
    flattenShift,
    flattenShiftList,
    flattenShiftN,
    flattenSubst,
    flattenSubstList,
    flattenApplyOrd,
    shiftApplyOrd,
    substApplyOrd,
    flattenBranchAt,
    shiftBranchAt,
    substBranchAt,
    shiftFieldsReady,
    substFieldsReady,
    flattenFieldsReady,
    flattenRValue,
    Answer (..),
    SameHead (..),
    flattenAnswer,
    answerSameHead,
    NeedField (..),
    fillNeedField (..),
    NeedFieldReady (..),
    NeedCtx (..),
    ctxDepth (..),
    fillNeedCtx (..),
    NeedCtxReady (..),
    LiftField (..),
    NeedStep (..),
    NeedStepsTo,
    lookupAlt,
    lookupShift,
    lookupSubst,
    lookupFlatten,
    ParR (..),
    ParRs (..),
    parRTarget,
    parRsTarget,
    parRRefl,
    parRsRefl,
    parRShift,
    parRsShift,
    parRSubst,
    parRsSubst,
    rStepParR,
    toFlatten,
    plusZeroR,
    plusSuccR,
    plusComm,
    plusAssoc,
    thickSame,
    derefCtxAt,
    liftFieldFlatten,
    needSoundPar,
    needSoundStar,
    NeedSoundResult (..),
    needSound,
    NeedCanStep (..),
    NeedValProgress (..),
    needProgress,
    needProgressValue,
    needStepTarget,
) where

import DHCore.Arith (LE (..), LTNat, leTrans, ltLeTrans, thickEq)
import DHCore.Dep.EraseThm.Runtime
import DHCore.Dep.EraseThm.RuntimeLemmas (
    shiftInstRTerm,
    shiftInstRTerms,
    shiftShiftRTerm,
    shiftSubstRTerm,
    substShiftRTerm,
    substShiftRTerms,
    substSubstRTerm,
    substSubstRTerms,
 )
import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RValue (..), rApplyOrd (..))
import DHCore.Dep.Prim (PrimLit (..), Signed)
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax (SlotTag (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusAssoc, plusComm, plusSucc, plusZero)
import Data.Nat.Order.Dependent (leAddL, leRefl, ltAddR, ltSuccToLe, notLtZero)
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Call-by-need via shared RLet bindings]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Pico (Eisenberg 2016, PhD thesis, Ch. 5; arXiv:1610.07978) and System DC
(Weirich et al. 2017, ICFP; DOI: 10.1145/3110275) specify Dependent Haskell
Core operational semantics and type erasure ('DHCore.Dep.Step' and
'DHCore.Dep.EraseThm.Step.RStep') using call-by-name reduction over erased
terms with zero-bit type and coercion markers ('RBox'/'RUnbox',
'RCoLam'/'RCoApp'). Real execution targets — GHC's STG machine, MicroHs
combinator graph reduction, and call-by-need Iota evaluators — execute
call-by-need with lazy sharing and in-place thunk updates.

Following Ariola & Felleisen (1997, JFP 7(3):265-301;
DOI: 10.1017/S0956796897002724) and Maraist, Odersky & Wadler (1998,
JFP 8(3):275-317; DOI: 10.1017/S0956796898003037), this module models
call-by-need directly on 'RTerm' via explicit shared 'RLet' bindings instead of
a separate global pointer store. This syntactic telescopic 'RLet' stack
corresponds to Launchbury's acyclic heap (Launchbury 1993, POPL;
DOI: 10.1145/158511.158618; Sestoft 1997, JFP 7(3):231-264;
DOI: 10.1017/S0956796897002712; Breitner 2018, JFP 28 e2;
DOI: 10.1017/S0956796817000144) while keeping every term closed under the
existing de Bruijn operations of 'DHCore.Dep.EraseThm.Runtime':

  * 'NBeta' turns @RApp (RLam b) e@ into @RLet e b@ without duplicating @e@.
  * 'NFix' turns @RFix e@ into @RLet (RFix e) e@ without duplicating @RFix e@,
    keeping the telescope strictly acyclic while sharing the fixpoint node.
  * 'NForce' evaluates a demanded @RLet@-bound thunk in place, advancing all
    shared occurrences at once under parallel reduction 'ParR' via 'parRSubst'
    (matching the parallel-reduction technique of 'DHCore.Dep.Par').
  * 'NDeref' copies a bound term only after it reaches an 'RValue', leaving
    'flatten' definitionally unchanged ('Refl').
  * 'NLift*' (Ariola-Felleisen / MOW associate rules) floats an inner 'RLet'
    out of any demanded position so 'Answer's remain exposed; every lift step
    leaves 'flatten' definitionally unchanged.

Because 'flatten' contracts every 'RLet' by substitution, every call-by-need
step simulates as either 0 steps ('Refl') or 1 parallel step ('ParR') on
'flatten'. Together with 'toFlatten' (@Star ParR e (flatten e)@) and
'flattenAnswer', this proves call-by-need soundness and observable head
agreement ('SameHead') relative to 'ParR', and 'needProgress' proves
call-by-need never gets stuck while the flattened call-by-name term can reduce
(terminating structurally on the measure @heapLetSize hs + letSize core@).
Converse completeness (via 'ParR' confluence and standardization) is planned
in @combinators.md@.
-}

-- | Shift a runtime term upward by @n@ indices at cutoff 'Zero'.
shiftN :: Nat -> RTerm -> RTerm
shiftN Zero e = e
shiftN (Succ n) e = shiftRTerm Zero (shiftN n e)

-- | Adding one shift at the top of @shiftN c e@ equals shifting at cutoff @c@.
shiftNTop :: foreach (c :: Nat) (e :: RTerm) -> shiftN (Succ c) e :~: shiftRTerm c (shiftN c e)
shiftNTop Zero _ = Refl
shiftNTop (Succ c) e = case shiftNTop c e of
    Refl -> case shiftShiftRTerm @Zero @c LEZero (shiftN c e) of Refl -> Refl

-- | Substituting at @c@ into a term shifted by @Succ c@ cancels one shift.
substShiftN ::
    foreach (c :: Nat) (s :: RTerm) (e :: RTerm) ->
    substRTerm c s (shiftN (Succ c) e) :~: shiftN c e
substShiftN c s e = case shiftNTop c e of
    Refl -> substShiftRTerm c s (shiftN c e)

-- | Specialized 'shiftSubstRTerm' at @i = Zero@.
shiftSubstRTerm0 ::
    foreach (c :: Nat) (s :: RTerm) (t :: RTerm) ->
    substRTerm (Succ c) (shiftRTerm Zero s) (shiftRTerm Zero t) :~: shiftRTerm Zero (substRTerm c s t)
shiftSubstRTerm0 c s t = shiftSubstRTerm Zero c LEZero s t

-- | Eliminate all shared 'RLet' bindings by call-by-name substitution.
flatten :: RTerm -> RTerm
flatten (RVar x) = RVar x
flatten (RLam b) = RLam (flatten b)
flatten (RIntAdd w f a) = RIntAdd w (flatten f) (flatten a)
flatten (RApp f a) = RApp (flatten f) (flatten a)
flatten (RBox b) = RBox (flatten b)
flatten (RUnbox e) = RUnbox (flatten e)
flatten (RCoLam b) = RCoLam (flatten b)
flatten (RCoApp e) = RCoApp (flatten e)
flatten (RCon d i ord es) = RCon d i ord (flattenList es)
flatten (RCase e alts) = RCase (flatten e) (flattenList alts)
flatten (RCaseR e alts) = RCaseR (flatten e) (flattenList alts)
flatten (RLet e b) = substRTerm Zero (flatten e) (flatten b)
flatten (RFix e) = RFix (flatten e)
flatten (RCaseLit e keys arms def) = RCaseLit (flatten e) keys (flattenList arms) (flatten def)
flatten (RLit l) = RLit l
flatten RAbsurd = RAbsurd

-- | Eliminate 'RLet' bindings in a list of runtime terms.
flattenList :: List RTerm -> List RTerm
flattenList [] = []
flattenList (e : es) = flatten e : flattenList es

-- | 'flatten' commutes with shifting.
flattenShift :: foreach (c :: Nat) (e :: RTerm) -> flatten (shiftRTerm c e) :~: shiftRTerm c (flatten e)
flattenShift _ (RVar _) = Refl
flattenShift c (RLam b) = case flattenShift (Succ c) b of Refl -> Refl
flattenShift c (RIntAdd w f a) = case flattenShift c f of
    Refl -> case flattenShift c a of Refl -> Refl
flattenShift c (RApp f a) = case flattenShift c f of
    Refl -> case flattenShift c a of Refl -> Refl
flattenShift c (RBox b) = case flattenShift (Succ c) b of Refl -> Refl
flattenShift c (RUnbox e) = case flattenShift c e of Refl -> Refl
flattenShift c (RCoLam b) = case flattenShift (Succ c) b of Refl -> Refl
flattenShift c (RCoApp e) = case flattenShift c e of Refl -> Refl
flattenShift c (RCon _ _ _ es) = case flattenShiftList c es of Refl -> Refl
flattenShift c (RCase e alts) = case flattenShift c e of
    Refl -> case flattenShiftList c alts of Refl -> Refl
flattenShift c (RCaseR e alts) = case flattenShift c e of
    Refl -> case flattenShiftList c alts of Refl -> Refl
flattenShift c (RLet e b) = case flattenShift c e of
    Refl -> case flattenShift (Succ c) b of
        Refl -> case shiftInstRTerm Zero c LEZero (flatten e) (flatten b) of Refl -> Refl
flattenShift c (RFix e) = case flattenShift (Succ c) e of Refl -> Refl
flattenShift c (RCaseLit e _ arms def) = case flattenShift c e of
    Refl -> case flattenShiftList (Succ c) arms of
        Refl -> case flattenShift (Succ c) def of Refl -> Refl
flattenShift _ (RLit _) = Refl
flattenShift _ RAbsurd = Refl

flattenShiftList :: foreach (c :: Nat) (es :: List RTerm) -> flattenList (shiftRTerms c es) :~: shiftRTerms c (flattenList es)
flattenShiftList _ [] = Refl
flattenShiftList c (e : es) = case flattenShift c e of
    Refl -> case flattenShiftList c es of Refl -> Refl

flattenShiftN :: foreach (n :: Nat) (e :: RTerm) -> flatten (shiftN n e) :~: shiftN n (flatten e)
flattenShiftN Zero _ = Refl
flattenShiftN (Succ n) e = case flattenShift Zero (shiftN n e) of
    Refl -> case flattenShiftN n e of Refl -> Refl

-- | 'flatten' commutes with substitution.
flattenSubst :: foreach (c :: Nat) (s :: RTerm) (e :: RTerm) -> flatten (substRTerm c s e) :~: substRTerm c (flatten s) (flatten e)
flattenSubst c s (RVar x) = flattenSubstVar s (thick c x)
  where
    flattenSubstVar :: foreach (u :: RTerm) (m :: Maybe Nat) -> flatten (substRVar u m) :~: substRVar (flatten u) m
    flattenSubstVar _ Nothing = Refl
    flattenSubstVar _ (Just _) = Refl
flattenSubst c s (RLam b) = case flattenShift Zero s of
    Refl -> case flattenSubst (Succ c) (shiftRTerm Zero s) b of Refl -> Refl
flattenSubst c s (RIntAdd w f a) = case flattenSubst c s f of
    Refl -> case flattenSubst c s a of Refl -> Refl
flattenSubst c s (RApp f a) = case flattenSubst c s f of
    Refl -> case flattenSubst c s a of Refl -> Refl
flattenSubst c s (RBox b) = case flattenShift Zero s of
    Refl -> case flattenSubst (Succ c) (shiftRTerm Zero s) b of Refl -> Refl
flattenSubst c s (RUnbox e) = case flattenSubst c s e of Refl -> Refl
flattenSubst c s (RCoLam b) = case flattenShift Zero s of
    Refl -> case flattenSubst (Succ c) (shiftRTerm Zero s) b of Refl -> Refl
flattenSubst c s (RCoApp e) = case flattenSubst c s e of Refl -> Refl
flattenSubst c s (RCon _ _ _ es) = case flattenSubstList c s es of Refl -> Refl
flattenSubst c s (RCase e alts) = case flattenSubst c s e of
    Refl -> case flattenSubstList c s alts of Refl -> Refl
flattenSubst c s (RCaseR e alts) = case flattenSubst c s e of
    Refl -> case flattenSubstList c s alts of Refl -> Refl
flattenSubst c s (RLet e b) = case flattenShift Zero s of
    Refl -> case flattenSubst c s e of
        Refl -> case flattenSubst (Succ c) (shiftRTerm Zero s) b of
            Refl -> case substSubstRTerm Zero c LEZero (flatten s) (flatten e) (flatten b) of Refl -> Refl
flattenSubst c s (RFix e) = case flattenShift Zero s of
    Refl -> case flattenSubst (Succ c) (shiftRTerm Zero s) e of Refl -> Refl
flattenSubst c s (RCaseLit e _ arms def) = case flattenShift Zero s of
    Refl -> case flattenSubst c s e of
        Refl -> case flattenSubstList (Succ c) (shiftRTerm Zero s) arms of
            Refl -> case flattenSubst (Succ c) (shiftRTerm Zero s) def of Refl -> Refl
flattenSubst _ _ (RLit _) = Refl
flattenSubst _ _ RAbsurd = Refl

flattenSubstList :: foreach (c :: Nat) (s :: RTerm) (es :: List RTerm) -> flattenList (substRTerms c s es) :~: substRTerms c (flatten s) (flattenList es)
flattenSubstList _ _ [] = Refl
flattenSubstList c s (e : es) = case flattenSubst c s e of
    Refl -> case flattenSubstList c s es of Refl -> Refl

-- | 'flatten' commutes with 'rApplyOrd'.
flattenApplyOrd ::
    foreach (ord :: List SlotTag) (alt :: RTerm) (es :: List RTerm) ->
    flatten (rApplyOrd ord alt es) :~: rApplyOrd ord (flatten alt) (flattenList es)
flattenApplyOrd [] _ _ = Refl
flattenApplyOrd (TagTy : ord) alt es = flattenApplyOrd ord (RUnbox alt) es
flattenApplyOrd (TagTyK : ord) alt es = flattenApplyOrd ord (RUnbox alt) es
flattenApplyOrd (TagTyArr : ord) alt es = flattenApplyOrd ord (RUnbox alt) es
flattenApplyOrd (TagCo : ord) alt es = flattenApplyOrd ord (RCoApp alt) es
flattenApplyOrd (TagPrim : _) _ [] = Refl
flattenApplyOrd (TagPrim : ord) alt (e : es) = case flattenShift Zero e of
    Refl -> flattenApplyOrd ord (RApp alt (RLam (shiftRTerm Zero e))) es
flattenApplyOrd (TagTm : _) _ [] = Refl
flattenApplyOrd (TagTm : ord) alt (e : es) = flattenApplyOrd ord (RApp alt e) es

-- | Shifting preserves 'rApplyOrd'.
shiftApplyOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (alt :: RTerm) (es :: List RTerm) ->
    shiftRTerm c (rApplyOrd ord alt es) :~: rApplyOrd ord (shiftRTerm c alt) (shiftRTerms c es)
shiftApplyOrd _ [] _ _ = Refl
shiftApplyOrd c (TagTy : ord) alt es = shiftApplyOrd c ord (RUnbox alt) es
shiftApplyOrd c (TagTyK : ord) alt es = shiftApplyOrd c ord (RUnbox alt) es
shiftApplyOrd c (TagTyArr : ord) alt es = shiftApplyOrd c ord (RUnbox alt) es
shiftApplyOrd c (TagCo : ord) alt es = shiftApplyOrd c ord (RCoApp alt) es
shiftApplyOrd _ (TagPrim : _) _ [] = Refl
shiftApplyOrd c (TagPrim : ord) alt (e : es) =
    case shiftShiftRTerm @Zero @c LEZero e of
        Refl -> shiftApplyOrd c ord (RApp alt (RLam (shiftRTerm Zero e))) es
shiftApplyOrd _ (TagTm : _) _ [] = Refl
shiftApplyOrd c (TagTm : ord) alt (e : es) = shiftApplyOrd c ord (RApp alt e) es

-- | Substituting preserves 'rApplyOrd'.
substApplyOrd ::
    foreach (c :: Nat) (s :: RTerm) (ord :: List SlotTag) (alt :: RTerm) (es :: List RTerm) ->
    substRTerm c s (rApplyOrd ord alt es) :~: rApplyOrd ord (substRTerm c s alt) (substRTerms c s es)
substApplyOrd _ _ [] _ _ = Refl
substApplyOrd c s (TagTy : ord) alt es = substApplyOrd c s ord (RUnbox alt) es
substApplyOrd c s (TagTyK : ord) alt es = substApplyOrd c s ord (RUnbox alt) es
substApplyOrd c s (TagTyArr : ord) alt es = substApplyOrd c s ord (RUnbox alt) es
substApplyOrd c s (TagCo : ord) alt es = substApplyOrd c s ord (RCoApp alt) es
substApplyOrd _ _ (TagPrim : _) _ [] = Refl
substApplyOrd c s (TagPrim : ord) alt (e : es) =
    case shiftSubstRTerm0 c s e of
        Refl -> substApplyOrd c s ord (RApp alt (RLam (shiftRTerm Zero e))) es
substApplyOrd _ _ (TagTm : _) _ [] = Refl
substApplyOrd c s (TagTm : ord) alt (e : es) = substApplyOrd c s ord (RApp alt e) es

-- | 'flatten' commutes with 'branchAt'.
flattenBranchAt ::
    foreach (m :: Maybe Nat) (arms :: List RTerm) (def :: RTerm) ->
    flatten (branchAt m arms def) :~: branchAt m (flattenList arms) (flatten def)
flattenBranchAt Nothing _ _ = Refl
flattenBranchAt (Just _) [] _ = Refl
flattenBranchAt (Just Zero) (_ : _) _ = Refl
flattenBranchAt (Just (Succ k)) (_ : arms) def = flattenBranchAt (Just k) arms def

shiftBranchAt ::
    foreach (c :: Nat) (m :: Maybe Nat) (arms :: List RTerm) (def :: RTerm) ->
    shiftRTerm c (branchAt m arms def) :~: branchAt m (shiftRTerms c arms) (shiftRTerm c def)
shiftBranchAt _ Nothing _ _ = Refl
shiftBranchAt _ (Just _) [] _ = Refl
shiftBranchAt _ (Just Zero) (_ : _) _ = Refl
shiftBranchAt c (Just (Succ k)) (_ : arms) def = shiftBranchAt c (Just k) arms def

substBranchAt ::
    foreach (c :: Nat) (s :: RTerm) (m :: Maybe Nat) (arms :: List RTerm) (def :: RTerm) ->
    substRTerm c s (branchAt m arms def) :~: branchAt m (substRTerms c s arms) (substRTerm c s def)
substBranchAt _ _ Nothing _ _ = Refl
substBranchAt _ _ (Just _) [] _ = Refl
substBranchAt _ _ (Just Zero) (_ : _) _ = Refl
substBranchAt c s (Just (Succ k)) (_ : arms) def = substBranchAt c s (Just k) arms def

-- | Substitution preserves ready primitive constructor fields.
substFieldsReady ::
    foreach (c :: Nat) (s :: RTerm) (ord :: List SlotTag) (es :: List RTerm) ->
    FieldsReady RLit ord es ->
    FieldsReady RLit ord (substRTerms c s es)
substFieldsReady _ _ [] _ ReadyEnd = ReadyEnd
substFieldsReady c s (_ : ord) (RLit _ : es) (ReadyPrim rest) = ReadyPrim (substFieldsReady c s ord es rest)
substFieldsReady c s (_ : ord) (_ : es) (ReadyLazy t rest) = ReadyLazy t (substFieldsReady c s ord es rest)
substFieldsReady c s (_ : ord) es (ReadyErased t rest) = ReadyErased t (substFieldsReady c s ord es rest)

-- | Shifting preserves ready primitive constructor fields.
shiftFieldsReady ::
    foreach (c :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    FieldsReady RLit ord es ->
    FieldsReady RLit ord (shiftRTerms c es)
shiftFieldsReady _ [] _ ReadyEnd = ReadyEnd
shiftFieldsReady c (_ : ord) (RLit _ : es) (ReadyPrim rest) = ReadyPrim (shiftFieldsReady c ord es rest)
shiftFieldsReady c (_ : ord) (_ : es) (ReadyLazy t rest) = ReadyLazy t (shiftFieldsReady c ord es rest)
shiftFieldsReady c (_ : ord) es (ReadyErased t rest) = ReadyErased t (shiftFieldsReady c ord es rest)

-- | 'flattenList' preserves ready primitive constructor fields.
flattenFieldsReady ::
    foreach (ord :: List SlotTag) (es :: List RTerm) ->
    FieldsReady RLit ord es ->
    FieldsReady RLit ord (flattenList es)
flattenFieldsReady [] _ ReadyEnd = ReadyEnd
flattenFieldsReady (_ : ord) (RLit _ : es) (ReadyPrim rest) = ReadyPrim (flattenFieldsReady ord es rest)
flattenFieldsReady (_ : ord) (_ : es) (ReadyLazy t rest) = ReadyLazy t (flattenFieldsReady ord es rest)
flattenFieldsReady (_ : ord) es (ReadyErased t rest) = ReadyErased t (flattenFieldsReady ord es rest)

-- | Substituting into an 'RValue' yields an 'RValue'.
substRValue :: foreach (c :: Nat) (s :: RTerm) (v :: RTerm) -> RValue v -> RValue (substRTerm c s v)
substRValue _ _ (RLam _) RVLam = RVLam
substRValue _ _ (RBox _) RVBox = RVBox
substRValue _ _ (RCoLam _) RVCoLam = RVCoLam
substRValue _ _ (RLit _) RVLit = RVLit
substRValue c s (RCon _ _ ord es) (RVCon r) = RVCon (substFieldsReady c s ord es r)

-- | Flattening an 'RValue' yields an 'RValue'.
flattenRValue :: foreach (v :: RTerm) -> RValue v -> RValue (flatten v)
flattenRValue (RLam _) RVLam = RVLam
flattenRValue (RBox _) RVBox = RVBox
flattenRValue (RCoLam _) RVCoLam = RVCoLam
flattenRValue (RLit _) RVLit = RVLit
flattenRValue (RCon _ _ ord es) (RVCon r) = RVCon (flattenFieldsReady ord es r)

-- | A call-by-need answer: zero or more shared 'RLet' bindings around an 'RValue'.
type Answer :: RTerm -> Type
data Answer a where
    AnsVal :: RValue v -> Answer v
    AnsLet :: Answer b -> Answer (RLet e b)

-- | Observable head agreement between a call-by-need 'Answer' and a call-by-name 'RValue'.
type SameHead :: RTerm -> RTerm -> Type
data SameHead a v where
    SHLam :: SameHead (RLam b1) (RLam b2)
    SHBox :: SameHead (RBox b1) (RBox b2)
    SHCoLam :: SameHead (RCoLam b1) (RCoLam b2)
    SHLit :: SameHead (RLit l) (RLit l)
    SHCon :: SameHead (RCon d i ord es1) (RCon d i ord es2)
    SHLet :: SameHead b v -> SameHead (RLet e b) v

-- | Every call-by-need 'Answer' flattens to a call-by-name 'RValue'.
flattenAnswer :: foreach (a :: RTerm) -> Answer a -> RValue (flatten a)
flattenAnswer a ans = case ans of
    AnsVal rv -> flattenRValue a rv
    AnsLet rest -> case a of
        RLet e b -> substRValue Zero (flatten e) (flatten b) (flattenAnswer b rest)

-- | Substitution preserves the observable head of a value.
sameHeadSubst ::
    foreach (c :: Nat) (s :: RTerm) (a :: RTerm) (v :: RTerm) ->
    SameHead a v ->
    SameHead a (substRTerm c s v)
sameHeadSubst _ _ (RLam _) (RLam _) SHLam = SHLam
sameHeadSubst _ _ (RBox _) (RBox _) SHBox = SHBox
sameHeadSubst _ _ (RCoLam _) (RCoLam _) SHCoLam = SHCoLam
sameHeadSubst _ _ (RLit _) (RLit _) SHLit = SHLit
sameHeadSubst _ _ (RCon _ _ _ _) (RCon _ _ _ _) SHCon = SHCon
sameHeadSubst c s (RLet _ b) v (SHLet sh) = SHLet (sameHeadSubst c s b v sh)

-- | Every call-by-need 'Answer' has the exact same observable head as its flattening.
answerSameHead :: foreach (a :: RTerm) -> Answer a -> SameHead a (flatten a)
answerSameHead a ans = case ans of
    AnsVal rv -> case rv of
        RVLam -> case a of RLam _ -> SHLam
        RVBox -> case a of RBox _ -> SHBox
        RVCoLam -> case a of RCoLam _ -> SHCoLam
        RVLit -> case a of RLit _ -> SHLit
        RVCon _ -> case a of RCon _ _ _ _ -> SHCon
    AnsLet rest -> case a of
        RLet e b -> SHLet (sameHeadSubst Zero (flatten e) b (flatten b) (answerSameHead b rest))

-- | Position of a demanded strict field inside a constructor argument list.
data NeedField
    = NFHere (List RTerm)
    | NFAfterPrim PrimLit NeedField
    | NFAfterLazy RTerm NeedField
    | NFAfterErased NeedField

-- | Plug a runtime term into a constructor field context.
fillNeedField :: NeedField -> RTerm -> List RTerm
fillNeedField (NFHere rest) h = h : rest
fillNeedField (NFAfterPrim l rest) h = RLit l : fillNeedField rest h
fillNeedField (NFAfterLazy x rest) h = x : fillNeedField rest h
fillNeedField (NFAfterErased rest) h = fillNeedField rest h

-- | Alignment proof for 'NeedField' against a constructor slot order.
data NeedFieldReady (ord :: List SlotTag) (nf :: NeedField) where
    NFRHere :: NeedFieldReady (TagPrim : ord) (NFHere rest)
    NFRAfterPrim :: NeedFieldReady ord nf -> NeedFieldReady (TagPrim : ord) (NFAfterPrim l nf)
    NFRAfterLazy :: LazySlot t -> NeedFieldReady ord nf -> NeedFieldReady (t : ord) (NFAfterLazy x nf)
    NFRAfterErased :: ErasedSlot t -> NeedFieldReady ord nf -> NeedFieldReady (t : ord) (NFAfterErased nf)

-- | First-order evaluation context capturing demanded occurrences of a bound variable.
data NeedCtx
    = NCHole
    | NCApp NeedCtx RTerm
    | NCUnbox NeedCtx
    | NCCoApp NeedCtx
    | NCCase NeedCtx (List RTerm)
    | NCCaseR NeedCtx (List RTerm)
    | NCIntAddLeft IntWidth NeedCtx RTerm
    | NCIntAddRight IntWidth Signed NeedCtx
    | NCCaseLit NeedCtx (List PrimLit) (List RTerm) RTerm
    | NCCon Nat Nat (List SlotTag) NeedField NeedCtx
    | NCLet RTerm NeedCtx
    | NCLetRhs NeedCtx NeedCtx

-- | Number of 'NCLet' binders enclosing the hole of a 'NeedCtx'.
ctxDepth :: NeedCtx -> Nat
ctxDepth NCHole = Zero
ctxDepth (NCApp q _) = ctxDepth q
ctxDepth (NCUnbox q) = ctxDepth q
ctxDepth (NCCoApp q) = ctxDepth q
ctxDepth (NCCase q _) = ctxDepth q
ctxDepth (NCCaseR q _) = ctxDepth q
ctxDepth (NCIntAddLeft _ q _) = ctxDepth q
ctxDepth (NCIntAddRight _ _ q) = ctxDepth q
ctxDepth (NCCaseLit q _ _ _) = ctxDepth q
ctxDepth (NCCon _ _ _ _ q) = ctxDepth q
ctxDepth (NCLet _ q) = Succ (ctxDepth q)
ctxDepth (NCLetRhs qRhs _) = ctxDepth qRhs

-- | Plug a runtime term into a 'NeedCtx'.
fillNeedCtx :: NeedCtx -> RTerm -> RTerm
fillNeedCtx NCHole h = h
fillNeedCtx (NCApp q a) h = RApp (fillNeedCtx q h) a
fillNeedCtx (NCUnbox q) h = RUnbox (fillNeedCtx q h)
fillNeedCtx (NCCoApp q) h = RCoApp (fillNeedCtx q h)
fillNeedCtx (NCCase q alts) h = RCase (fillNeedCtx q h) alts
fillNeedCtx (NCCaseR q alts) h = RCaseR (fillNeedCtx q h) alts
fillNeedCtx (NCIntAddLeft w q b) h = RIntAdd w (fillNeedCtx q h) b
fillNeedCtx (NCIntAddRight w a q) h = RIntAdd w (RLit (LInt a)) (fillNeedCtx q h)
fillNeedCtx (NCCaseLit q keys arms def) h = RCaseLit (fillNeedCtx q h) keys arms def
fillNeedCtx (NCCon d i ord nf q) h = RCon d i ord (fillNeedField nf (fillNeedCtx q h))
fillNeedCtx (NCLet rhs q) h = RLet rhs (fillNeedCtx q h)
fillNeedCtx (NCLetRhs qRhs qBody) h = RLet (fillNeedCtx qRhs h) (fillNeedCtx qBody (RVar (ctxDepth qBody)))

-- | Proof that every constructor node in a 'NeedCtx' respects 'NeedFieldReady'.
data NeedCtxReady (q :: NeedCtx) where
    NCRHole :: NeedCtxReady NCHole
    NCRApp :: NeedCtxReady q -> NeedCtxReady (NCApp q a)
    NCRUnbox :: NeedCtxReady q -> NeedCtxReady (NCUnbox q)
    NCRCoApp :: NeedCtxReady q -> NeedCtxReady (NCCoApp q)
    NCRCase :: NeedCtxReady q -> NeedCtxReady (NCCase q alts)
    NCRCaseR :: NeedCtxReady q -> NeedCtxReady (NCCaseR q alts)
    NCRIntAddLeft :: NeedCtxReady q -> NeedCtxReady (NCIntAddLeft w q b)
    NCRIntAddRight :: NeedCtxReady q -> NeedCtxReady (NCIntAddRight w a q)
    NCRCaseLit :: NeedCtxReady q -> NeedCtxReady (NCCaseLit q keys arms def)
    NCRCon :: NeedFieldReady ord nf -> NeedCtxReady q -> NeedCtxReady (NCCon d i ord nf q)
    NCRLet :: NeedCtxReady q -> NeedCtxReady (NCLet rhs q)
    NCRLetRhs :: NeedCtxReady qRhs -> NeedCtxReady qBody -> NeedCtxReady (NCLetRhs qRhs qBody)

-- | Float an 'RLet' out of a demanded strict constructor field.
data LiftField (ord :: List SlotTag) (es :: List RTerm) (rhs :: RTerm) (fs :: List RTerm) where
    LFHere ::
        LiftField (TagPrim : ord) (RLet rhs body : rest) rhs (body : shiftRTerms Zero rest)
    LFAfterPrim ::
        LiftField ord es rhs fs ->
        LiftField (TagPrim : ord) (RLit l : es) rhs (RLit l : fs)
    LFAfterLazy ::
        LazySlot t ->
        LiftField ord es rhs fs ->
        LiftField (t : ord) (x : es) rhs (shiftRTerm Zero x : fs)
    LFAfterErased ::
        ErasedSlot t ->
        LiftField ord es rhs fs ->
        LiftField (t : ord) es rhs fs

-- | Single-step call-by-need operational semantics on 'RTerm'.
type NeedStep :: RTerm -> RTerm -> Type
data NeedStep a b where
    -- | Call-by-need beta allocates a shared 'RLet' instead of duplicating @e@.
    NBeta :: NeedStep (RApp (RLam b) e) (RLet e b)
    -- | Call-by-need fixpoint shares @RFix e@ in an 'RLet'.
    NFix :: NeedStep (RFix e) (RLet (RFix e) e)
    NUnbox :: NeedStep (RUnbox (RBox b)) (substRTerm Zero RAbsurd b)
    NCoBeta :: NeedStep (RCoApp (RCoLam b)) (substRTerm Zero RAbsurd b)
    NCase :: FieldsReady RLit ord es -> Lookup alts i alt -> NeedStep (RCase (RCon d i ord es) alts) (rApplyOrd ord alt es)
    NCaseR :: FieldsReady RLit ord es -> Lookup alts i alt -> NeedStep (RCaseR (RCon d i ord es) alts) (RCoApp (rApplyOrd ord alt es))
    NIntAddValues :: NeedStep (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) (RLit (LInt (addMachineInt w a b)))
    NCaseLit :: NeedStep (RCaseLit (RLit l) keys arms def) (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def))
    NConField :: FieldStep RLit NeedStep ord es fs -> NeedStep (RCon d i ord es) (RCon d i ord fs)
    -- | Evaluation-context congruences.
    NAppL :: NeedStep f f' -> NeedStep (RApp f a) (RApp f' a)
    NUnboxCong :: NeedStep e e' -> NeedStep (RUnbox e) (RUnbox e')
    NCoAppCong :: NeedStep f f' -> NeedStep (RCoApp f) (RCoApp f')
    NCaseScrut :: NeedStep e e' -> NeedStep (RCase e alts) (RCase e' alts)
    NCaseRScrut :: NeedStep e e' -> NeedStep (RCaseR e alts) (RCaseR e' alts)
    NIntAddLeft :: NeedStep a a' -> NeedStep (RIntAdd w a b) (RIntAdd w a' b)
    NIntAddRight :: NeedStep b b' -> NeedStep (RIntAdd w (RLit (LInt a)) b) (RIntAdd w (RLit (LInt a)) b')
    NCaseLitScrut :: NeedStep e e' -> NeedStep (RCaseLit e keys arms def) (RCaseLit e' keys arms def)
    NLetBody :: NeedStep b b' -> NeedStep (RLet e b) (RLet e b')
    -- | Dereference a shared 'RValue' at the demanded focus.
    NDeref ::
        Is q ->
        RValue v ->
        NeedCtxReady q ->
        NeedStep
            (RLet v (fillNeedCtx q (RVar (ctxDepth q))))
            (RLet v (fillNeedCtx q (shiftN (Succ (ctxDepth q)) v)))
    -- | Force a shared thunk in place when its binding is demanded.
    NForce ::
        Is q ->
        NeedCtxReady q ->
        NeedStep e e' ->
        NeedStep
            (RLet e (fillNeedCtx q (RVar (ctxDepth q))))
            (RLet e' (fillNeedCtx q (RVar (ctxDepth q))))
    -- | Administrative 'RLet' floating out of demanded positions.
    NLiftLet :: NeedStep (RLet (RLet e1 e2) b) (RLet e1 (RLet e2 (shiftRTerm (Succ Zero) b)))
    NLiftApp :: NeedStep (RApp (RLet e f) a) (RLet e (RApp f (shiftRTerm Zero a)))
    NLiftUnbox :: NeedStep (RUnbox (RLet e f)) (RLet e (RUnbox f))
    NLiftCoApp :: NeedStep (RCoApp (RLet e f)) (RLet e (RCoApp f))
    NLiftCase :: NeedStep (RCase (RLet e f) alts) (RLet e (RCase f (shiftRTerms Zero alts)))
    NLiftCaseR :: NeedStep (RCaseR (RLet e f) alts) (RLet e (RCaseR f (shiftRTerms Zero alts)))
    NLiftIntAddLeft :: NeedStep (RIntAdd w (RLet e a) b) (RLet e (RIntAdd w a (shiftRTerm Zero b)))
    NLiftIntAddRight :: NeedStep (RIntAdd w (RLit (LInt a)) (RLet e b)) (RLet e (RIntAdd w (RLit (LInt a)) b))
    NLiftCaseLit :: NeedStep (RCaseLit (RLet e f) keys arms def) (RLet e (RCaseLit f keys (shiftRTerms (Succ Zero) arms) (shiftRTerm (Succ Zero) def)))
    NLiftConField :: LiftField ord es rhs fs -> NeedStep (RCon d i ord es) (RLet rhs (RCon d i ord fs))

-- | Reflexive-transitive closure of 'NeedStep'.
type NeedStepsTo = Star NeedStep

lookupAlt :: foreach (xs :: List RTerm) -> Lookup xs i x -> Is x
lookupAlt (x : _) LHere = Is x
lookupAlt (_ : xs) (LThere l) = lookupAlt xs l

fieldStepTarget :: foreach (es :: List RTerm) -> FieldStep RLit NeedStep ord es fs -> Is fs
fieldStepTarget (e : es) (FieldHere st) = case needStepTarget e st of Is e' -> Is (e' : es)
fieldStepTarget (e : es) (FieldPastPrim rest) = case fieldStepTarget es rest of Is fs -> Is (e : fs)
fieldStepTarget (e : es) (FieldPastLazy _ rest) = case fieldStepTarget es rest of Is fs -> Is (e : fs)
fieldStepTarget es (FieldPastErased _ rest) = fieldStepTarget es rest

data LiftTarget rhs fs where
    LiftTarget :: Is rhs -> Is fs -> LiftTarget rhs fs

liftFieldTarget :: foreach (es :: List RTerm) -> LiftField ord es rhs fs -> LiftTarget rhs fs
liftFieldTarget (RLet rhs body : rest) LFHere = LiftTarget (Is rhs) (Is (body : shiftRTerms Zero rest))
liftFieldTarget (RLit l : es) (LFAfterPrim rest) = case liftFieldTarget es rest of
    LiftTarget rhs (Is fs) -> LiftTarget rhs (Is (RLit l : fs))
liftFieldTarget (x : es) (LFAfterLazy _ rest) = case liftFieldTarget es rest of
    LiftTarget rhs (Is fs) -> LiftTarget rhs (Is (shiftRTerm Zero x : fs))
liftFieldTarget es (LFAfterErased _ rest) = liftFieldTarget es rest

-- | Recover the target term of a 'NeedStep' as a retained witness.
needStepTarget :: foreach (a :: RTerm) -> NeedStep a b -> Is b
needStepTarget (RApp (RLam b) e) NBeta = Is (RLet e b)
needStepTarget (RFix e) NFix = Is (RLet (RFix e) e)
needStepTarget (RUnbox (RBox b)) NUnbox = Is (substRTerm Zero RAbsurd b)
needStepTarget (RCoApp (RCoLam b)) NCoBeta = Is (substRTerm Zero RAbsurd b)
needStepTarget (RCase (RCon _ _ ord es) alts) (NCase _ hit) = case lookupAlt alts hit of
    Is alt -> Is (rApplyOrd ord alt es)
needStepTarget (RCaseR (RCon _ _ ord es) alts) (NCaseR _ hit) = case lookupAlt alts hit of
    Is alt -> Is (RCoApp (rApplyOrd ord alt es))
needStepTarget (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) NIntAddValues =
    Is (RLit (LInt (addMachineInt w a b)))
needStepTarget (RIntAdd w a b) (NIntAddLeft st) =
    case needStepTarget a st of Is a' -> Is (RIntAdd w a' b)
needStepTarget (RIntAdd w a b) (NIntAddRight st) =
    case needStepTarget b st of Is b' -> Is (RIntAdd w a b')
needStepTarget (RIntAdd w (RLet e a) b) NLiftIntAddLeft =
    Is (RLet e (RIntAdd w a (shiftRTerm Zero b)))
needStepTarget (RIntAdd w a (RLet e b)) NLiftIntAddRight = Is (RLet e (RIntAdd w a b))
needStepTarget (RCaseLit (RLit l) keys arms def) NCaseLit = Is (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def))
needStepTarget (RCon d i ord es) (NConField fs) = case fieldStepTarget es fs of
    Is es' -> Is (RCon d i ord es')
needStepTarget (RApp f a) (NAppL st) = case needStepTarget f st of Is f' -> Is (RApp f' a)
needStepTarget (RUnbox e) (NUnboxCong st) = case needStepTarget e st of Is e' -> Is (RUnbox e')
needStepTarget (RCoApp f) (NCoAppCong st) = case needStepTarget f st of Is f' -> Is (RCoApp f')
needStepTarget (RCase e alts) (NCaseScrut st) = case needStepTarget e st of Is e' -> Is (RCase e' alts)
needStepTarget (RCaseR e alts) (NCaseRScrut st) = case needStepTarget e st of Is e' -> Is (RCaseR e' alts)
needStepTarget (RCaseLit e keys arms def) (NCaseLitScrut st) = case needStepTarget e st of Is e' -> Is (RCaseLit e' keys arms def)
needStepTarget (RLet e b) (NLetBody st) = case needStepTarget b st of Is b' -> Is (RLet e b')
needStepTarget (RLet v _) (NDeref (Is q) _ _) = Is (RLet v (fillNeedCtx q (shiftN (Succ (ctxDepth q)) v)))
needStepTarget (RLet e _) (NForce (Is q) _ st) = case needStepTarget e st of
    Is e' -> Is (RLet e' (fillNeedCtx q (RVar (ctxDepth q))))
needStepTarget (RLet (RLet e1 e2) b) NLiftLet = Is (RLet e1 (RLet e2 (shiftRTerm (Succ Zero) b)))
needStepTarget (RApp (RLet e f) a) NLiftApp = Is (RLet e (RApp f (shiftRTerm Zero a)))
needStepTarget (RUnbox (RLet e f)) NLiftUnbox = Is (RLet e (RUnbox f))
needStepTarget (RCoApp (RLet e f)) NLiftCoApp = Is (RLet e (RCoApp f))
needStepTarget (RCase (RLet e f) alts) NLiftCase = Is (RLet e (RCase f (shiftRTerms Zero alts)))
needStepTarget (RCaseR (RLet e f) alts) NLiftCaseR = Is (RLet e (RCaseR f (shiftRTerms Zero alts)))
needStepTarget (RCaseLit (RLet e f) keys arms def) NLiftCaseLit =
    Is (RLet e (RCaseLit f keys (shiftRTerms (Succ Zero) arms) (shiftRTerm (Succ Zero) def)))
needStepTarget (RCon d i ord es) (NLiftConField lf) = case liftFieldTarget es lf of
    LiftTarget (Is rhs) (Is fs) -> Is (RLet rhs (RCon d i ord fs))

-- | Parallel reduction on 'RTerm'.
type ParR :: RTerm -> RTerm -> Type
data ParR a b where
    PRVar :: ParR (RVar x) (RVar x)
    PRLam :: ParR b b' -> ParR (RLam b) (RLam b')
    PRApp :: ParR f f' -> ParR a a' -> ParR (RApp f a) (RApp f' a')
    PRBox :: ParR b b' -> ParR (RBox b) (RBox b')
    PRUnbox :: ParR e e' -> ParR (RUnbox e) (RUnbox e')
    PRCoLam :: ParR b b' -> ParR (RCoLam b) (RCoLam b')
    PRCoApp :: ParR e e' -> ParR (RCoApp e) (RCoApp e')
    PRCon :: ParRs es es' -> ParR (RCon d i ord es) (RCon d i ord es')
    PRCase :: ParR e e' -> ParRs alts alts' -> ParR (RCase e alts) (RCase e' alts')
    PRCaseR :: ParR e e' -> ParRs alts alts' -> ParR (RCaseR e alts) (RCaseR e' alts')
    PRLet :: ParR e e' -> ParR b b' -> ParR (RLet e b) (RLet e' b')
    PRFix :: ParR e e' -> ParR (RFix e) (RFix e')
    PRIntAdd :: ParR a a' -> ParR b b' -> ParR (RIntAdd w a b) (RIntAdd w a' b')
    PRIntAddValues :: ParR (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) (RLit (LInt (addMachineInt w a b)))
    PRCaseLit :: ParR e e' -> ParRs arms arms' -> ParR def def' -> ParR (RCaseLit e keys arms def) (RCaseLit e' keys arms' def')
    PRLit :: ParR (RLit l) (RLit l)
    PRAbsurd :: ParR RAbsurd RAbsurd
    PRBeta :: ParR b b' -> ParR e e' -> ParR (RApp (RLam b) e) (substRTerm Zero e' b')
    PRUnboxRed :: ParR b b' -> ParR (RUnbox (RBox b)) (substRTerm Zero RAbsurd b')
    PRCoBeta :: ParR b b' -> ParR (RCoApp (RCoLam b)) (substRTerm Zero RAbsurd b')
    PRCaseRed ::
        FieldsReady RLit ord es ->
        ParRs es es' ->
        Lookup alts i alt ->
        ParR alt alt' ->
        ParR (RCase (RCon d i ord es) alts) (rApplyOrd ord alt' es')
    PRCaseRRed ::
        FieldsReady RLit ord es ->
        ParRs es es' ->
        Lookup alts i alt ->
        ParR alt alt' ->
        ParR (RCaseR (RCon d i ord es) alts) (RCoApp (rApplyOrd ord alt' es'))
    PRCaseLitRed ::
        ParR (branchAt (findLit l keys) arms def) arm' ->
        ParR (RCaseLit (RLit l) keys arms def) (substRTerm Zero (RLit l) arm')
    PRLetRed :: ParR e e' -> ParR b b' -> ParR (RLet e b) (substRTerm Zero e' b')
    PRFixRed :: ParR e e' -> ParR (RFix e) (substRTerm Zero (RFix e') e')

-- | Pointwise parallel reduction on lists of runtime terms.
type ParRs :: List RTerm -> List RTerm -> Type
data ParRs xs ys where
    PRsNil :: ParRs [] []
    PRsCons :: ParR x y -> ParRs xs ys -> ParRs (x : xs) (y : ys)

-- | Reflexivity of 'ParR'.
parRRefl :: foreach (e :: RTerm) -> ParR e e
parRRefl (RVar _) = PRVar
parRRefl (RLam b) = PRLam (parRRefl b)
parRRefl (RIntAdd w f a) = PRIntAdd (parRRefl f) (parRRefl a)
parRRefl (RApp f a) = PRApp (parRRefl f) (parRRefl a)
parRRefl (RBox b) = PRBox (parRRefl b)
parRRefl (RUnbox e) = PRUnbox (parRRefl e)
parRRefl (RCoLam b) = PRCoLam (parRRefl b)
parRRefl (RCoApp e) = PRCoApp (parRRefl e)
parRRefl (RCon _ _ _ es) = PRCon (parRsRefl es)
parRRefl (RCase e alts) = PRCase (parRRefl e) (parRsRefl alts)
parRRefl (RCaseR e alts) = PRCaseR (parRRefl e) (parRsRefl alts)
parRRefl (RLet e b) = PRLet (parRRefl e) (parRRefl b)
parRRefl (RFix e) = PRFix (parRRefl e)
parRRefl (RCaseLit e _ arms def) = PRCaseLit (parRRefl e) (parRsRefl arms) (parRRefl def)
parRRefl (RLit _) = PRLit
parRRefl RAbsurd = PRAbsurd

-- | Reflexivity of 'ParRs'.
parRsRefl :: foreach (es :: List RTerm) -> ParRs es es
parRsRefl [] = PRsNil
parRsRefl (e : es) = PRsCons (parRRefl e) (parRsRefl es)

lookupShift :: foreach (c :: Nat) (xs :: List RTerm) -> Lookup xs i x -> Lookup (shiftRTerms c xs) i (shiftRTerm c x)
lookupShift _ (_ : _) LHere = LHere
lookupShift c (_ : xs) (LThere l) = LThere (lookupShift c xs l)

lookupSubst :: foreach (c :: Nat) (s :: RTerm) (xs :: List RTerm) -> Lookup xs i x -> Lookup (substRTerms c s xs) i (substRTerm c s x)
lookupSubst _ _ (_ : _) LHere = LHere
lookupSubst c s (_ : xs) (LThere l) = LThere (lookupSubst c s xs l)

lookupFlatten :: foreach (xs :: List RTerm) -> Lookup xs i x -> Lookup (flattenList xs) i (flatten x)
lookupFlatten (_ : _) LHere = LHere
lookupFlatten (_ : xs) (LThere l) = LThere (lookupFlatten xs l)

-- | Shifting preserves 'ParR'.
parRShift :: foreach (c :: Nat) (a :: RTerm) (b :: RTerm) -> ParR a b -> ParR (shiftRTerm c a) (shiftRTerm c b)
parRShift _ (RVar _) _ PRVar = PRVar
parRShift c (RLam b1) (RLam b2) (PRLam p) = PRLam (parRShift (Succ c) b1 b2 p)
parRShift c (RIntAdd w f1 a1) (RIntAdd _ f2 a2) (PRIntAdd pf pa) = PRIntAdd (parRShift c f1 f2 pf) (parRShift c a1 a2 pa)
parRShift c (RApp f1 a1) (RApp f2 a2) (PRApp pf pa) = PRApp (parRShift c f1 f2 pf) (parRShift c a1 a2 pa)
parRShift c (RBox b1) (RBox b2) (PRBox p) = PRBox (parRShift (Succ c) b1 b2 p)
parRShift c (RUnbox e1) (RUnbox e2) (PRUnbox p) = PRUnbox (parRShift c e1 e2 p)
parRShift c (RCoLam b1) (RCoLam b2) (PRCoLam p) = PRCoLam (parRShift (Succ c) b1 b2 p)
parRShift c (RCoApp e1) (RCoApp e2) (PRCoApp p) = PRCoApp (parRShift c e1 e2 p)
parRShift c (RCon _ _ _ es1) (RCon _ _ _ es2) (PRCon ps) = PRCon (parRsShift c es1 es2 ps)
parRShift c (RCase e1 as1) (RCase e2 as2) (PRCase pe pas) = PRCase (parRShift c e1 e2 pe) (parRsShift c as1 as2 pas)
parRShift c (RCaseR e1 as1) (RCaseR e2 as2) (PRCaseR pe pas) = PRCaseR (parRShift c e1 e2 pe) (parRsShift c as1 as2 pas)
parRShift c (RLet e1 b1) (RLet e2 b2) (PRLet pe pb) = PRLet (parRShift c e1 e2 pe) (parRShift (Succ c) b1 b2 pb)
parRShift c (RFix e1) (RFix e2) (PRFix p) = PRFix (parRShift (Succ c) e1 e2 p)
parRShift c (RCaseLit e1 _ as1 d1) (RCaseLit e2 _ as2 d2) (PRCaseLit pe pas pd) =
    PRCaseLit (parRShift c e1 e2 pe) (parRsShift (Succ c) as1 as2 pas) (parRShift (Succ c) d1 d2 pd)
parRShift _ (RLit _) _ PRLit = PRLit
parRShift _ RAbsurd _ PRAbsurd = PRAbsurd
parRShift _ (RIntAdd _ (RLit (LInt _)) (RLit (LInt _))) _ PRIntAddValues = PRIntAddValues
parRShift c (RApp (RLam b1) e1) _ (PRBeta pb pe) =
    case parRTarget b1 pb of
        Is b2 -> case parRTarget e1 pe of
            Is e2 -> case shiftInstRTerm Zero c LEZero e2 b2 of
                Refl -> PRBeta (parRShift (Succ c) b1 b2 pb) (parRShift c e1 e2 pe)
parRShift c (RUnbox (RBox b1)) _ (PRUnboxRed pb) =
    case parRTarget b1 pb of
        Is b2 -> case shiftInstRTerm Zero c LEZero RAbsurd b2 of
            Refl -> PRUnboxRed (parRShift (Succ c) b1 b2 pb)
parRShift c (RCoApp (RCoLam b1)) _ (PRCoBeta pb) =
    case parRTarget b1 pb of
        Is b2 -> case shiftInstRTerm Zero c LEZero RAbsurd b2 of
            Refl -> PRCoBeta (parRShift (Succ c) b1 b2 pb)
parRShift c (RCase (RCon _ _ ord es1) alts) _ (PRCaseRed ready pes hit palt) =
    case parRsTarget es1 pes of
        Is es2 -> case lookupAlt alts hit of
            Is alt1 -> case parRTarget alt1 palt of
                Is alt2 -> case shiftApplyOrd c ord alt2 es2 of
                    Refl -> PRCaseRed (shiftFieldsReady c ord es1 ready) (parRsShift c es1 es2 pes) (lookupShift c alts hit) (parRShift c alt1 alt2 palt)
parRShift c (RCaseR (RCon _ _ ord es1) alts) _ (PRCaseRRed ready pes hit palt) =
    case parRsTarget es1 pes of
        Is es2 -> case lookupAlt alts hit of
            Is alt1 -> case parRTarget alt1 palt of
                Is alt2 -> case shiftApplyOrd c ord alt2 es2 of
                    Refl -> PRCaseRRed (shiftFieldsReady c ord es1 ready) (parRsShift c es1 es2 pes) (lookupShift c alts hit) (parRShift c alt1 alt2 palt)
parRShift c (RCaseLit (RLit l) keys arms def) _ (PRCaseLitRed parm) =
    case parRTarget (branchAt (findLit l keys) arms def) parm of
        Is arm2 -> case shiftInstRTerm Zero c LEZero (RLit l) arm2 of
            Refl -> case shiftBranchAt (Succ c) (findLit l keys) arms def of
                Refl -> PRCaseLitRed (parRShift (Succ c) (branchAt (findLit l keys) arms def) arm2 parm)
parRShift c (RLet e1 b1) _ (PRLetRed pe pb) =
    case parRTarget e1 pe of
        Is e2 -> case parRTarget b1 pb of
            Is b2 -> case shiftInstRTerm Zero c LEZero e2 b2 of
                Refl -> PRLetRed (parRShift c e1 e2 pe) (parRShift (Succ c) b1 b2 pb)
parRShift c (RFix e1) _ (PRFixRed pe) =
    case parRTarget e1 pe of
        Is e2 -> case shiftInstRTerm Zero c LEZero (RFix e2) e2 of
            Refl -> PRFixRed (parRShift (Succ c) e1 e2 pe)

parRsShift :: foreach (c :: Nat) (xs :: List RTerm) (ys :: List RTerm) -> ParRs xs ys -> ParRs (shiftRTerms c xs) (shiftRTerms c ys)
parRsShift _ [] [] PRsNil = PRsNil
parRsShift c (x : xs) (y : ys) (PRsCons p ps) = PRsCons (parRShift c x y p) (parRsShift c xs ys ps)

parRTarget :: foreach (a :: RTerm) -> ParR a b -> Is b
parRTarget (RVar x) PRVar = Is (RVar x)
parRTarget (RLam b) (PRLam p) = case parRTarget b p of Is b' -> Is (RLam b')
parRTarget (RIntAdd w f a) (PRIntAdd pf pa) = case parRTarget f pf of
    Is f' -> case parRTarget a pa of Is a' -> Is (RIntAdd w f' a')
parRTarget (RApp f a) (PRApp pf pa) = case parRTarget f pf of
    Is f' -> case parRTarget a pa of Is a' -> Is (RApp f' a')
parRTarget (RBox b) (PRBox p) = case parRTarget b p of Is b' -> Is (RBox b')
parRTarget (RUnbox e) (PRUnbox p) = case parRTarget e p of Is e' -> Is (RUnbox e')
parRTarget (RCoLam b) (PRCoLam p) = case parRTarget b p of Is b' -> Is (RCoLam b')
parRTarget (RCoApp e) (PRCoApp p) = case parRTarget e p of Is e' -> Is (RCoApp e')
parRTarget (RCon d i ord es) (PRCon ps) = case parRsTarget es ps of Is es' -> Is (RCon d i ord es')
parRTarget (RCase e as) (PRCase pe pas) = case parRTarget e pe of
    Is e' -> case parRsTarget as pas of Is as' -> Is (RCase e' as')
parRTarget (RCaseR e as) (PRCaseR pe pas) = case parRTarget e pe of
    Is e' -> case parRsTarget as pas of Is as' -> Is (RCaseR e' as')
parRTarget (RLet e b) (PRLet pe pb) = case parRTarget e pe of
    Is e' -> case parRTarget b pb of Is b' -> Is (RLet e' b')
parRTarget (RFix e) (PRFix p) = case parRTarget e p of Is e' -> Is (RFix e')
parRTarget (RCaseLit e ks as d) (PRCaseLit pe pas pd) = case parRTarget e pe of
    Is e' -> case parRsTarget as pas of
        Is as' -> case parRTarget d pd of Is d' -> Is (RCaseLit e' ks as' d')
parRTarget (RLit l) PRLit = Is (RLit l)
parRTarget RAbsurd PRAbsurd = Is RAbsurd
parRTarget (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) PRIntAddValues = Is (RLit (LInt (addMachineInt w a b)))
parRTarget (RApp (RLam b) e) (PRBeta pb pe) = case parRTarget b pb of
    Is b' -> case parRTarget e pe of Is e' -> Is (substRTerm Zero e' b')
parRTarget (RUnbox (RBox b)) (PRUnboxRed pb) = case parRTarget b pb of Is b' -> Is (substRTerm Zero RAbsurd b')
parRTarget (RCoApp (RCoLam b)) (PRCoBeta pb) = case parRTarget b pb of Is b' -> Is (substRTerm Zero RAbsurd b')
parRTarget (RCase (RCon _ _ ord es) alts) (PRCaseRed _ pes hit palt) = case parRsTarget es pes of
    Is es' -> case lookupAlt alts hit of
        Is alt -> case parRTarget alt palt of Is alt' -> Is (rApplyOrd ord alt' es')
parRTarget (RCaseR (RCon _ _ ord es) alts) (PRCaseRRed _ pes hit palt) = case parRsTarget es pes of
    Is es' -> case lookupAlt alts hit of
        Is alt -> case parRTarget alt palt of Is alt' -> Is (RCoApp (rApplyOrd ord alt' es'))
parRTarget (RCaseLit (RLit l) keys arms def) (PRCaseLitRed parm) =
    case parRTarget (branchAt (findLit l keys) arms def) parm of Is arm' -> Is (substRTerm Zero (RLit l) arm')
parRTarget (RLet e b) (PRLetRed pe pb) = case parRTarget e pe of
    Is e' -> case parRTarget b pb of Is b' -> Is (substRTerm Zero e' b')
parRTarget (RFix e) (PRFixRed pe) = case parRTarget e pe of Is e' -> Is (substRTerm Zero (RFix e') e')

parRsTarget :: foreach (xs :: List RTerm) -> ParRs xs ys -> Is ys
parRsTarget [] PRsNil = Is []
parRsTarget (x : xs) (PRsCons p ps) = case parRTarget x p of
    Is y -> case parRsTarget xs ps of Is ys -> Is (y : ys)

-- | Parallel substitution preserves 'ParR'.
parRSubst ::
    foreach (c :: Nat) (s1 :: RTerm) (s2 :: RTerm) (a :: RTerm) (b :: RTerm) ->
    ParR s1 s2 ->
    ParR a b ->
    ParR (substRTerm c s1 a) (substRTerm c s2 b)
parRSubst c _ _ (RVar x) _ ps PRVar = case thick c x of
    Nothing -> ps
    Just _ -> PRVar
parRSubst c s1 s2 (RLam b1) (RLam b2) ps (PRLam pb) =
    PRLam (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) b1 b2 (parRShift Zero s1 s2 ps) pb)
parRSubst c s1 s2 (RIntAdd w f1 a1) (RIntAdd _ f2 a2) ps (PRIntAdd pf pa) =
    PRIntAdd (parRSubst c s1 s2 f1 f2 ps pf) (parRSubst c s1 s2 a1 a2 ps pa)
parRSubst c s1 s2 (RApp f1 a1) (RApp f2 a2) ps (PRApp pf pa) =
    PRApp (parRSubst c s1 s2 f1 f2 ps pf) (parRSubst c s1 s2 a1 a2 ps pa)
parRSubst c s1 s2 (RBox b1) (RBox b2) ps (PRBox pb) =
    PRBox (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) b1 b2 (parRShift Zero s1 s2 ps) pb)
parRSubst c s1 s2 (RUnbox e1) (RUnbox e2) ps (PRUnbox pe) =
    PRUnbox (parRSubst c s1 s2 e1 e2 ps pe)
parRSubst c s1 s2 (RCoLam b1) (RCoLam b2) ps (PRCoLam pb) =
    PRCoLam (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) b1 b2 (parRShift Zero s1 s2 ps) pb)
parRSubst c s1 s2 (RCoApp e1) (RCoApp e2) ps (PRCoApp pe) =
    PRCoApp (parRSubst c s1 s2 e1 e2 ps pe)
parRSubst c s1 s2 (RCon _ _ _ es1) (RCon _ _ _ es2) ps (PRCon pes) =
    PRCon (parRsSubst c s1 s2 es1 es2 ps pes)
parRSubst c s1 s2 (RCase e1 as1) (RCase e2 as2) ps (PRCase pe pas) =
    PRCase (parRSubst c s1 s2 e1 e2 ps pe) (parRsSubst c s1 s2 as1 as2 ps pas)
parRSubst c s1 s2 (RCaseR e1 as1) (RCaseR e2 as2) ps (PRCaseR pe pas) =
    PRCaseR (parRSubst c s1 s2 e1 e2 ps pe) (parRsSubst c s1 s2 as1 as2 ps pas)
parRSubst c s1 s2 (RLet e1 b1) (RLet e2 b2) ps (PRLet pe pb) =
    PRLet (parRSubst c s1 s2 e1 e2 ps pe) (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) b1 b2 (parRShift Zero s1 s2 ps) pb)
parRSubst c s1 s2 (RFix e1) (RFix e2) ps (PRFix pe) =
    PRFix (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) e1 e2 (parRShift Zero s1 s2 ps) pe)
parRSubst c s1 s2 (RCaseLit e1 _ as1 d1) (RCaseLit e2 _ as2 d2) ps (PRCaseLit pe pas pd) =
    let ps' = parRShift Zero s1 s2 ps
     in PRCaseLit
            (parRSubst c s1 s2 e1 e2 ps pe)
            (parRsSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) as1 as2 ps' pas)
            (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) d1 d2 ps' pd)
parRSubst _ _ _ (RLit _) _ _ PRLit = PRLit
parRSubst _ _ _ RAbsurd _ _ PRAbsurd = PRAbsurd
parRSubst _ _ _ (RIntAdd _ (RLit (LInt _)) (RLit (LInt _))) _ _ PRIntAddValues = PRIntAddValues
parRSubst c s1 s2 (RApp (RLam b1) e1) _ ps (PRBeta pb pe) =
    case parRTarget b1 pb of
        Is b2 -> case parRTarget e1 pe of
            Is e2 -> case substSubstRTerm Zero c LEZero s2 e2 b2 of
                Refl ->
                    PRBeta
                        (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) b1 b2 (parRShift Zero s1 s2 ps) pb)
                        (parRSubst c s1 s2 e1 e2 ps pe)
parRSubst c s1 s2 (RUnbox (RBox b1)) _ ps (PRUnboxRed pb) =
    case parRTarget b1 pb of
        Is b2 -> case substSubstRTerm Zero c LEZero s2 RAbsurd b2 of
            Refl -> PRUnboxRed (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) b1 b2 (parRShift Zero s1 s2 ps) pb)
parRSubst c s1 s2 (RCoApp (RCoLam b1)) _ ps (PRCoBeta pb) =
    case parRTarget b1 pb of
        Is b2 -> case substSubstRTerm Zero c LEZero s2 RAbsurd b2 of
            Refl -> PRCoBeta (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) b1 b2 (parRShift Zero s1 s2 ps) pb)
parRSubst c s1 s2 (RCase (RCon _ _ ord es1) alts) _ ps (PRCaseRed ready pes hit palt) =
    case parRsTarget es1 pes of
        Is es2 -> case lookupAlt alts hit of
            Is alt1 -> case parRTarget alt1 palt of
                Is alt2 -> case substApplyOrd c s2 ord alt2 es2 of
                    Refl ->
                        PRCaseRed
                            (substFieldsReady c s1 ord es1 ready)
                            (parRsSubst c s1 s2 es1 es2 ps pes)
                            (lookupSubst c s1 alts hit)
                            (parRSubst c s1 s2 alt1 alt2 ps palt)
parRSubst c s1 s2 (RCaseR (RCon _ _ ord es1) alts) _ ps (PRCaseRRed ready pes hit palt) =
    case parRsTarget es1 pes of
        Is es2 -> case lookupAlt alts hit of
            Is alt1 -> case parRTarget alt1 palt of
                Is alt2 -> case substApplyOrd c s2 ord alt2 es2 of
                    Refl ->
                        PRCaseRRed
                            (substFieldsReady c s1 ord es1 ready)
                            (parRsSubst c s1 s2 es1 es2 ps pes)
                            (lookupSubst c s1 alts hit)
                            (parRSubst c s1 s2 alt1 alt2 ps palt)
parRSubst c s1 s2 (RCaseLit (RLit l) keys arms def) _ ps (PRCaseLitRed parm) =
    case parRTarget (branchAt (findLit l keys) arms def) parm of
        Is arm2 -> case substSubstRTerm Zero c LEZero s2 (RLit l) arm2 of
            Refl -> case substBranchAt (Succ c) (shiftRTerm Zero s1) (findLit l keys) arms def of
                Refl ->
                    PRCaseLitRed
                        ( parRSubst
                            (Succ c)
                            (shiftRTerm Zero s1)
                            (shiftRTerm Zero s2)
                            (branchAt (findLit l keys) arms def)
                            arm2
                            (parRShift Zero s1 s2 ps)
                            parm
                        )
parRSubst c s1 s2 (RLet e1 b1) _ ps (PRLetRed pe pb) =
    case parRTarget e1 pe of
        Is e2 -> case parRTarget b1 pb of
            Is b2 -> case substSubstRTerm Zero c LEZero s2 e2 b2 of
                Refl ->
                    PRLetRed
                        (parRSubst c s1 s2 e1 e2 ps pe)
                        (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) b1 b2 (parRShift Zero s1 s2 ps) pb)
parRSubst c s1 s2 (RFix e1) _ ps (PRFixRed pe) =
    case parRTarget e1 pe of
        Is e2 -> case substSubstRTerm Zero c LEZero s2 (RFix e2) e2 of
            Refl -> PRFixRed (parRSubst (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) e1 e2 (parRShift Zero s1 s2 ps) pe)

parRsSubst ::
    foreach (c :: Nat) (s1 :: RTerm) (s2 :: RTerm) (xs :: List RTerm) (ys :: List RTerm) ->
    ParR s1 s2 ->
    ParRs xs ys ->
    ParRs (substRTerms c s1 xs) (substRTerms c s2 ys)
parRsSubst _ _ _ [] [] _ PRsNil = PRsNil
parRsSubst c s1 s2 (x : xs) (y : ys) ps (PRsCons p rest) =
    PRsCons (parRSubst c s1 s2 x y ps p) (parRsSubst c s1 s2 xs ys ps rest)

-- | Every call-by-name 'RStep' is a single parallel step 'ParR'.
rStepParR :: foreach (a :: RTerm) (b :: RTerm) -> RStep a b -> ParR a b
rStepParR (RCon _ _ _ es) (RCon _ _ _ fs) (RSConField step) = PRCon (fieldRStepParR es fs step)
  where
    fieldRStepParR ::
        foreach (xs :: List RTerm) (ys :: List RTerm) ->
        FieldStep RLit RStep ord xs ys ->
        ParRs xs ys
    fieldRStepParR (x : xs) (y : _) (FieldHere st) = PRsCons (rStepParR x y st) (parRsRefl xs)
    fieldRStepParR (x : xs) (_ : ys) (FieldPastPrim st) = PRsCons (parRRefl x) (fieldRStepParR xs ys st)
    fieldRStepParR (x : xs) (_ : ys) (FieldPastLazy _ st) = PRsCons (parRRefl x) (fieldRStepParR xs ys st)
    fieldRStepParR xs ys (FieldPastErased _ st) = fieldRStepParR xs ys st
rStepParR (RApp (RLam b) e) _ RSBeta = PRBeta (parRRefl b) (parRRefl e)
rStepParR (RUnbox (RBox b)) _ RSUnbox = PRUnboxRed (parRRefl b)
rStepParR (RCoApp (RCoLam b)) _ RSCoBeta = PRCoBeta (parRRefl b)
rStepParR (RIntAdd _ a b) (RIntAdd _ a' _) (RSIntAddLeft st) = PRIntAdd (rStepParR a a' st) (parRRefl b)
rStepParR (RIntAdd _ _ b) (RIntAdd _ _ b') (RSIntAddRight st) = PRIntAdd PRLit (rStepParR b b' st)
rStepParR (RIntAdd _ _ _) _ RSIntAddValues = PRIntAddValues
rStepParR (RApp f a) (RApp f' _) (RSAppL st) = PRApp (rStepParR f f' st) (parRRefl a)
rStepParR (RUnbox e) (RUnbox e') (RSUnboxCong st) = PRUnbox (rStepParR e e' st)
rStepParR (RCoApp f) (RCoApp f') (RSCoAppCong st) = PRCoApp (rStepParR f f' st)
rStepParR (RCaseLit e _ arms def) (RCaseLit e' _ _ _) (RSCaseLitScrut st) =
    PRCaseLit (rStepParR e e' st) (parRsRefl arms) (parRRefl def)
rStepParR (RCaseLit (RLit l) keys arms def) _ RSLitCase =
    PRCaseLitRed (parRRefl (branchAt (findLit l keys) arms def))
rStepParR (RCase e alts) (RCase e' _) (RSCaseScrut st) = PRCase (rStepParR e e' st) (parRsRefl alts)
rStepParR (RCase (RCon _ _ _ es) alts) _ (RSCase ready hit) = case lookupAlt alts hit of
    Is alt -> PRCaseRed ready (parRsRefl es) hit (parRRefl alt)
rStepParR (RCaseR e alts) (RCaseR e' _) (RSCaseRScrut st) = PRCaseR (rStepParR e e' st) (parRsRefl alts)
rStepParR (RCaseR (RCon _ _ _ es) alts) _ (RSCaseR ready hit) = case lookupAlt alts hit of
    Is alt -> PRCaseRRed ready (parRsRefl es) hit (parRRefl alt)
rStepParR (RLet e b) _ RSLet = PRLetRed (parRRefl e) (parRRefl b)
rStepParR (RFix e) _ RSFix = PRFixRed (parRRefl e)

-- | Every runtime term reduces to its 'flatten' in one parallel step.
toFlatten :: foreach (e :: RTerm) -> ParR e (flatten e)
toFlatten (RVar _) = PRVar
toFlatten (RLam b) = PRLam (toFlatten b)
toFlatten (RIntAdd w f a) = PRIntAdd (toFlatten f) (toFlatten a)
toFlatten (RApp f a) = PRApp (toFlatten f) (toFlatten a)
toFlatten (RBox b) = PRBox (toFlatten b)
toFlatten (RUnbox e) = PRUnbox (toFlatten e)
toFlatten (RCoLam b) = PRCoLam (toFlatten b)
toFlatten (RCoApp e) = PRCoApp (toFlatten e)
toFlatten (RCon _ _ _ es) = PRCon (toFlattenList es)
toFlatten (RCase e alts) = PRCase (toFlatten e) (toFlattenList alts)
toFlatten (RCaseR e alts) = PRCaseR (toFlatten e) (toFlattenList alts)
toFlatten (RLet e b) = PRLetRed (toFlatten e) (toFlatten b)
toFlatten (RFix e) = PRFix (toFlatten e)
toFlatten (RCaseLit e _ arms def) = PRCaseLit (toFlatten e) (toFlattenList arms) (toFlatten def)
toFlatten (RLit _) = PRLit
toFlatten RAbsurd = PRAbsurd

toFlattenList :: foreach (es :: List RTerm) -> ParRs es (flattenList es)
toFlattenList [] = PRsNil
toFlattenList (e : es) = PRsCons (toFlatten e) (toFlattenList es)

-- | Helper: dereferencing a bound value at depth @c + ctxDepth q@ leaves 'flatten' unchanged.
derefFieldAt ::
    foreach (c :: Nat) (fv :: RTerm) (nf :: NeedField) (h1 :: RTerm) (h2 :: RTerm) ->
    substRTerm c (shiftN c fv) (flatten h1) :~: substRTerm c (shiftN c fv) (flatten h2) ->
    substRTerms c (shiftN c fv) (flattenList (fillNeedField nf h1))
        :~: substRTerms c (shiftN c fv) (flattenList (fillNeedField nf h2))
derefFieldAt _ _ (NFHere _) _ _ eq = case eq of Refl -> Refl
derefFieldAt c fv (NFAfterPrim _ rest) h1 h2 eq = case derefFieldAt c fv rest h1 h2 eq of Refl -> Refl
derefFieldAt c fv (NFAfterLazy _ rest) h1 h2 eq = case derefFieldAt c fv rest h1 h2 eq of Refl -> Refl
derefFieldAt c fv (NFAfterErased rest) h1 h2 eq = derefFieldAt c fv rest h1 h2 eq

-- | Right identity of 'plus', re-exported from @dependent-base@.
plusZeroR :: foreach (c :: Nat) -> plus c Zero :~: c
plusZeroR = plusZero

-- | Right successor law of 'plus', re-exported from @dependent-base@.
plusSuccR :: foreach (c :: Nat) (d :: Nat) -> plus c (Succ d) :~: Succ (plus c d)
plusSuccR = plusSucc

-- | Self-thickening returns 'Nothing', re-exported from @dependent-math@.
thickSame :: foreach (n :: Nat) -> thick n n :~: Nothing
thickSame = thickEq

-- | Dereferencing a shared binding anywhere in 'NeedCtx' preserves 'flatten' exactly.
derefCtxAt ::
    foreach (c :: Nat) (v :: RTerm) (q :: NeedCtx) ->
    substRTerm c (shiftN c (flatten v)) (flatten (fillNeedCtx q (RVar (plus c (ctxDepth q)))))
        :~: substRTerm c (shiftN c (flatten v)) (flatten (fillNeedCtx q (shiftN (Succ (plus c (ctxDepth q))) v)))
derefCtxAt c v NCHole = case plusZeroR c of
    Refl -> case flattenShiftN (Succ c) v of
        Refl -> case thickSame c of
            Refl -> case substShiftN c (shiftN c (flatten v)) (flatten v) of Refl -> Refl
derefCtxAt c v (NCApp q _) = case derefCtxAt c v q of Refl -> Refl
derefCtxAt c v (NCUnbox q) = case derefCtxAt c v q of Refl -> Refl
derefCtxAt c v (NCCoApp q) = case derefCtxAt c v q of Refl -> Refl
derefCtxAt c v (NCCase q _) = case derefCtxAt c v q of Refl -> Refl
derefCtxAt c v (NCCaseR q _) = case derefCtxAt c v q of Refl -> Refl
derefCtxAt c v (NCIntAddLeft _ q _) = case derefCtxAt c v q of Refl -> Refl
derefCtxAt c v (NCIntAddRight _ _ q) = case derefCtxAt c v q of Refl -> Refl
derefCtxAt c v (NCCaseLit q _ _ _) = case derefCtxAt c v q of Refl -> Refl
derefCtxAt c v (NCCon _ _ _ nf q) =
    case derefFieldAt
        c
        (flatten v)
        nf
        (fillNeedCtx q (RVar (plus c (ctxDepth q))))
        (fillNeedCtx q (shiftN (Succ (plus c (ctxDepth q))) v))
        (derefCtxAt c v q) of
        Refl -> Refl
derefCtxAt c v (NCLet rhs q) =
    let s = shiftN c (flatten v)
        d = ctxDepth q
     in case plusSuccR c d of
            Refl ->
                case substSubstRTerm Zero c LEZero s (flatten rhs) (flatten (fillNeedCtx q (RVar (Succ (plus c d))))) of
                    Refl ->
                        case substSubstRTerm Zero c LEZero s (flatten rhs) (flatten (fillNeedCtx q (shiftN (Succ (Succ (plus c d))) v))) of
                            Refl -> case derefCtxAt (Succ c) v q of Refl -> Refl
derefCtxAt c v (NCLetRhs qRhs qBody) =
    let s = shiftN c (flatten v)
        b = flatten (fillNeedCtx qBody (RVar (ctxDepth qBody)))
        r1 = flatten (fillNeedCtx qRhs (RVar (plus c (ctxDepth qRhs))))
        r2 = flatten (fillNeedCtx qRhs (shiftN (Succ (plus c (ctxDepth qRhs))) v))
     in case substSubstRTerm Zero c LEZero s r1 b of
            Refl -> case substSubstRTerm Zero c LEZero s r2 b of
                Refl -> case derefCtxAt c v qRhs of Refl -> Refl

-- | Floating an 'RLet' out of a strict constructor field preserves 'flattenList' exactly.
liftFieldFlatten ::
    foreach (ord :: List SlotTag) (es :: List RTerm) (rhs :: RTerm) (fs :: List RTerm) ->
    LiftField ord es rhs fs ->
    flattenList es :~: substRTerms Zero (flatten rhs) (flattenList fs)
liftFieldFlatten (_ : _) (RLet rhs _ : rest) _ _ LFHere =
    case flattenShiftList Zero rest of
        Refl -> case substShiftRTerms Zero (flatten rhs) (flattenList rest) of Refl -> Refl
liftFieldFlatten (_ : ord) (RLit _ : es) rhs (_ : fs) (LFAfterPrim rest) =
    case liftFieldFlatten ord es rhs fs rest of Refl -> Refl
liftFieldFlatten (_ : ord) (x : es) rhs (_ : fs) (LFAfterLazy _ rest) =
    case flattenShift Zero x of
        Refl -> case substShiftRTerm Zero (flatten rhs) (flatten x) of
            Refl -> case liftFieldFlatten ord es rhs fs rest of Refl -> Refl
liftFieldFlatten (_ : ord) es rhs fs (LFAfterErased _ rest) =
    liftFieldFlatten ord es rhs fs rest

-- | Call-by-need soundness (single step): every 'NeedStep' simulates under 'ParR' on 'flatten'.
needSoundPar :: foreach (a :: RTerm) (b :: RTerm) -> NeedStep a b -> ParR (flatten a) (flatten b)
needSoundPar (RApp (RLam b) e) _ NBeta = PRBeta (parRRefl (flatten b)) (parRRefl (flatten e))
needSoundPar (RFix e) _ NFix = PRFixRed (parRRefl (flatten e))
needSoundPar (RUnbox (RBox b)) _ NUnbox = case flattenSubst Zero RAbsurd b of
    Refl -> PRUnboxRed (parRRefl (flatten b))
needSoundPar (RCoApp (RCoLam b)) _ NCoBeta = case flattenSubst Zero RAbsurd b of
    Refl -> PRCoBeta (parRRefl (flatten b))
needSoundPar (RCase (RCon _ _ ord es) alts) _ (NCase ready hit) = case lookupAlt alts hit of
    Is alt -> case flattenApplyOrd ord alt es of
        Refl -> PRCaseRed (flattenFieldsReady ord es ready) (parRsRefl (flattenList es)) (lookupFlatten alts hit) (parRRefl (flatten alt))
needSoundPar (RCaseR (RCon _ _ ord es) alts) _ (NCaseR ready hit) = case lookupAlt alts hit of
    Is alt -> case flattenApplyOrd ord alt es of
        Refl -> PRCaseRRed (flattenFieldsReady ord es ready) (parRsRefl (flattenList es)) (lookupFlatten alts hit) (parRRefl (flatten alt))
needSoundPar (RIntAdd _ _ _) _ NIntAddValues = PRIntAddValues
needSoundPar (RIntAdd _ a b) (RIntAdd _ a' _) (NIntAddLeft st) =
    PRIntAdd (needSoundPar a a' st) (parRRefl (flatten b))
needSoundPar (RIntAdd _ _ b) (RIntAdd _ _ b') (NIntAddRight st) =
    PRIntAdd PRLit (needSoundPar b b' st)
needSoundPar (RIntAdd w (RLet e a) b) _ NLiftIntAddLeft =
    case flattenShift Zero b of
        Refl -> case substShiftRTerm Zero (flatten e) (flatten b) of
            Refl -> parRRefl (RIntAdd w (substRTerm Zero (flatten e) (flatten a)) (flatten b))
needSoundPar (RIntAdd w (RLit (LInt a)) (RLet e b)) _ NLiftIntAddRight =
    parRRefl (RIntAdd w (RLit (LInt a)) (substRTerm Zero (flatten e) (flatten b)))
needSoundPar (RCaseLit (RLit l) keys arms def) _ NCaseLit =
    case flattenSubst Zero (RLit l) (branchAt (findLit l keys) arms def) of
        Refl -> case flattenBranchAt (findLit l keys) arms def of
            Refl -> PRCaseLitRed (parRRefl (branchAt (findLit l keys) (flattenList arms) (flatten def)))
needSoundPar (RCon _ _ _ es) (RCon _ _ _ fs) (NConField step) = PRCon (needFieldSound es fs step)
  where
    needFieldSound ::
        foreach (xs :: List RTerm) (ys :: List RTerm) ->
        FieldStep RLit NeedStep ord xs ys ->
        ParRs (flattenList xs) (flattenList ys)
    needFieldSound (x : xs) (y : _) (FieldHere st) = PRsCons (needSoundPar x y st) (parRsRefl (flattenList xs))
    needFieldSound (x : xs) (_ : ys) (FieldPastPrim st) = PRsCons (parRRefl (flatten x)) (needFieldSound xs ys st)
    needFieldSound (x : xs) (_ : ys) (FieldPastLazy _ st) = PRsCons (parRRefl (flatten x)) (needFieldSound xs ys st)
    needFieldSound xs ys (FieldPastErased _ st) = needFieldSound xs ys st
needSoundPar (RApp f a) (RApp f' _) (NAppL st) = PRApp (needSoundPar f f' st) (parRRefl (flatten a))
needSoundPar (RUnbox e) (RUnbox e') (NUnboxCong st) = PRUnbox (needSoundPar e e' st)
needSoundPar (RCoApp f) (RCoApp f') (NCoAppCong st) = PRCoApp (needSoundPar f f' st)
needSoundPar (RCase e alts) (RCase e' _) (NCaseScrut st) = PRCase (needSoundPar e e' st) (parRsRefl (flattenList alts))
needSoundPar (RCaseR e alts) (RCaseR e' _) (NCaseRScrut st) = PRCaseR (needSoundPar e e' st) (parRsRefl (flattenList alts))
needSoundPar (RCaseLit e _ arms def) (RCaseLit e' _ _ _) (NCaseLitScrut st) =
    PRCaseLit (needSoundPar e e' st) (parRsRefl (flattenList arms)) (parRRefl (flatten def))
needSoundPar (RLet e b) (RLet _ b') (NLetBody st) =
    parRSubst Zero (flatten e) (flatten e) (flatten b) (flatten b') (parRRefl (flatten e)) (needSoundPar b b' st)
needSoundPar (RLet v _) _ (NDeref (Is q) _ _) =
    case derefCtxAt Zero v q of
        Refl -> parRRefl (substRTerm Zero (flatten v) (flatten (fillNeedCtx q (RVar (ctxDepth q)))))
needSoundPar (RLet e _) (RLet e' _) (NForce (Is q) _ st) =
    let bodyF = flatten (fillNeedCtx q (RVar (ctxDepth q)))
     in parRSubst Zero (flatten e) (flatten e') bodyF bodyF (needSoundPar e e' st) (parRRefl bodyF)
needSoundPar (RLet (RLet e1 e2) b) _ NLiftLet =
    case flattenShift (Succ Zero) b of
        Refl -> case substSubstRTerm Zero Zero LEZero (flatten e1) (flatten e2) (shiftRTerm (Succ Zero) (flatten b)) of
            Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero (flatten e1)) (flatten b) of
                Refl -> parRRefl (substRTerm Zero (substRTerm Zero (flatten e1) (flatten e2)) (flatten b))
needSoundPar (RApp (RLet e f) a) _ NLiftApp =
    case flattenShift Zero a of
        Refl -> case substShiftRTerm Zero (flatten e) (flatten a) of
            Refl -> parRRefl (RApp (substRTerm Zero (flatten e) (flatten f)) (flatten a))
needSoundPar (RUnbox (RLet e f)) _ NLiftUnbox =
    parRRefl (RUnbox (substRTerm Zero (flatten e) (flatten f)))
needSoundPar (RCoApp (RLet e f)) _ NLiftCoApp =
    parRRefl (RCoApp (substRTerm Zero (flatten e) (flatten f)))
needSoundPar (RCase (RLet e f) alts) _ NLiftCase =
    case flattenShiftList Zero alts of
        Refl -> case substShiftRTerms Zero (flatten e) (flattenList alts) of
            Refl -> parRRefl (RCase (substRTerm Zero (flatten e) (flatten f)) (flattenList alts))
needSoundPar (RCaseR (RLet e f) alts) _ NLiftCaseR =
    case flattenShiftList Zero alts of
        Refl -> case substShiftRTerms Zero (flatten e) (flattenList alts) of
            Refl -> parRRefl (RCaseR (substRTerm Zero (flatten e) (flatten f)) (flattenList alts))
needSoundPar (RCaseLit (RLet e f) keys arms def) _ NLiftCaseLit =
    case flattenShiftList (Succ Zero) arms of
        Refl -> case flattenShift (Succ Zero) def of
            Refl -> case substShiftRTerms (Succ Zero) (shiftRTerm Zero (flatten e)) (flattenList arms) of
                Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero (flatten e)) (flatten def) of
                    Refl -> parRRefl (RCaseLit (substRTerm Zero (flatten e) (flatten f)) keys (flattenList arms) (flatten def))
needSoundPar (RCon d i ord es) (RLet rhs (RCon _ _ _ fs)) (NLiftConField lf) =
    case liftFieldFlatten ord es rhs fs lf of
        Refl -> parRRefl (RCon d i ord (substRTerms Zero (flatten rhs) (flattenList fs)))

-- | Multi-step call-by-need soundness under 'Star ParR'.
needSoundStar :: foreach (a :: RTerm) (b :: RTerm) -> NeedStepsTo a b -> Star ParR (flatten a) (flatten b)
needSoundStar _ _ StarRefl = StarRefl
needSoundStar a b (StarStep st rest) = case needStepTarget a st of
    Is mid -> StarStep (needSoundPar a mid st) (needSoundStar mid b rest)

-- | End-to-end call-by-need soundness certificate for an 'Answer'.
data NeedSoundResult a ans where
    NeedSoundResult ::
        Star ParR a (flatten ans) ->
        RValue (flatten ans) ->
        SameHead ans (flatten ans) ->
        NeedSoundResult a ans

-- | Any call-by-need trace to an 'Answer' simulates under 'Star ParR' to an 'RValue' with the exact same head.
needSound ::
    foreach (a :: RTerm) (ans :: RTerm) ->
    NeedStepsTo a ans ->
    Answer ans ->
    NeedSoundResult a ans
needSound a ans steps isAns =
    NeedSoundResult
        (starTrans (starSingle (toFlatten a)) (needSoundStar a ans steps))
        (flattenAnswer ans isAns)
        (answerSameHead ans isAns)

-- | Witness that a runtime term can take at least one call-by-need step.
data NeedCanStep a where
    NeedCanStep :: Is b -> NeedStep a b -> NeedCanStep a

-- | Outcome of analyzing a call-by-name step under a heap stack @closeHeap hs (flatten core)@.
closeHeap :: List RTerm -> RTerm -> RTerm
closeHeap [] e = e
closeHeap (r : hs) e = closeHeap hs (substRTerm Zero (flatten r) e)

closeHeapList :: List RTerm -> List RTerm -> List RTerm
closeHeapList [] es = es
closeHeapList (r : hs) es = closeHeapList hs (substRTerms Zero (flatten r) es)

-- | Wrap a stack of 'RLet' bindings around @core@ (head of list is innermost, index 0).
wrapLets :: List RTerm -> RTerm -> RTerm
wrapLets [] core = core
wrapLets (r : hs) core = wrapLets hs (RLet r core)

-- | Wrap a stack of 'RLet' bindings outermost-first.
wrapOuter :: List RTerm -> RTerm -> RTerm
wrapOuter [] core = core
wrapOuter (r : hs) core = RLet r (wrapOuter hs core)

revAcc :: List RTerm -> List RTerm -> List RTerm
revAcc [] acc = acc
revAcc (x : xs) acc = revAcc xs (x : acc)

wrapLetsOuterAcc ::
    foreach (xs :: List RTerm) (acc :: List RTerm) (core :: RTerm) ->
    wrapOuter (revAcc xs acc) core :~: wrapLets xs (wrapOuter acc core)
wrapLetsOuterAcc [] _ _ = Refl
wrapLetsOuterAcc (x : xs) acc core = wrapLetsOuterAcc xs (x : acc) core

wrapLetsOuter :: foreach (xs :: List RTerm) (core :: RTerm) -> wrapOuter (revAcc xs []) core :~: wrapLets xs core
wrapLetsOuter xs core = wrapLetsOuterAcc xs [] core

-- | Flattening 'wrapLets' equals 'closeHeap' on the flattened core.
flattenWrapLets :: foreach (hs :: List RTerm) (core :: RTerm) -> flatten (wrapLets hs core) :~: closeHeap hs (flatten core)
flattenWrapLets [] _ = Refl
flattenWrapLets (r : hs) core = flattenWrapLets hs (RLet r core)

-- | Lift a 'NeedStep' inside @core@ through all enclosing 'RLet' bindings in @hs@.
liftNeedLets :: foreach (hs :: List RTerm) (core :: RTerm) -> NeedCanStep core -> NeedCanStep (wrapLets hs core)
liftNeedLets [] _ st = st
liftNeedLets (r : hs) core (NeedCanStep (Is core') st) =
    liftNeedLets hs (RLet r core) (NeedCanStep (Is (RLet r core')) (NLetBody st))

-- | Plug a consumer context @qBody@ under the @rhs@ leaf of an outer 'NeedCtx'.
data PluggedOuter (k :: Nat) (ts :: List RTerm) (rhs :: RTerm) (qBody :: NeedCtx) (d :: Nat) where
    PluggedOuter ::
        Is q' ->
        NeedCtxReady q' ->
        ctxDepth q' :~: d ->
        fillNeedCtx q' (RVar (plus k (ctxDepth q'))) :~: wrapOuter ts (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody)))) ->
        PluggedOuter k ts rhs qBody d

plugOuter ::
    foreach (k :: Nat) (ts :: List RTerm) (rhs :: RTerm) (qRhs :: NeedCtx) (qBody :: NeedCtx) ->
    NeedCtxReady qRhs ->
    NeedCtxReady qBody ->
    fillNeedCtx qRhs (RVar (plus k (ctxDepth qRhs))) :~: wrapOuter ts rhs ->
    PluggedOuter k ts rhs qBody (ctxDepth qRhs)
plugOuter _ [] _ qRhs qBody rqRhs rqBody Refl =
    PluggedOuter (Is (NCLetRhs qRhs qBody)) (NCRLetRhs rqRhs rqBody) Refl Refl
plugOuter k (t : ts) rhs qRhs qBody rqRhs rqBody eq = case qRhs of
    NCLet _ q1 -> case rqRhs of
        NCRLet rq1 -> case plusSuccR k (ctxDepth q1) of
            Refl -> case eq of
                Refl -> case plugOuter (Succ k) ts rhs q1 qBody rq1 rqBody Refl of
                    PluggedOuter (Is q1') rq1' Refl Refl ->
                        case plusSuccR k (ctxDepth q1') of
                            Refl -> PluggedOuter (Is (NCLet t q1')) (NCRLet rq1') Refl Refl
    NCLetRhs qT qInner -> case rqRhs of
        NCRLetRhs rqT rqInner -> case eq of
            Refl -> case plugOuter Zero ts rhs qInner qBody rqInner rqBody Refl of
                PluggedOuter (Is qInner') rqInner' _ Refl ->
                    PluggedOuter (Is (NCLetRhs qT qInner')) (NCRLetRhs rqT rqInner') Refl Refl
    NCHole -> case eq of {}
    NCApp _ _ -> case eq of {}
    NCUnbox _ -> case eq of {}
    NCCoApp _ -> case eq of {}
    NCCase _ _ -> case eq of {}
    NCCaseR _ _ -> case eq of {}
    NCIntAddLeft _ _ _ -> case eq of {}
    NCIntAddRight _ _ _ -> case eq of {}
    NCCaseLit _ _ _ _ -> case eq of {}
    NCCon _ _ _ _ _ -> case eq of {}

-- | Lift any 'NeedStep' of @wrapOuter ts rhs@ into @wrapOuter ts (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody))))@.
liftOuterStep ::
    foreach (ts :: List RTerm) (rhs :: RTerm) (qBody :: NeedCtx) ->
    NeedCtxReady qBody ->
    NeedStep (wrapOuter ts rhs) next ->
    NeedCanStep (wrapOuter ts (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody)))))
liftOuterStep [] rhs qBody rqBody st = case needStepTarget rhs st of
    Is rhs' -> NeedCanStep (Is (RLet rhs' (fillNeedCtx qBody (RVar (ctxDepth qBody))))) (NForce (Is qBody) rqBody st)
liftOuterStep (t : ts) rhs qBody rqBody st = case st of
    NLetBody st' -> case liftOuterStep ts rhs qBody rqBody st' of
        NeedCanStep (Is mid) stMid -> NeedCanStep (Is (RLet t mid)) (NLetBody stMid)
    NLiftLet -> case t of
        RLet e1 e2 ->
            NeedCanStep
                (Is (RLet e1 (RLet e2 (shiftRTerm (Succ Zero) (wrapOuter ts (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody)))))))))
                NLiftLet
    NDeref (Is qRhs) rv rqRhs -> case plugOuter Zero ts rhs qRhs qBody rqRhs rqBody Refl of
        PluggedOuter (Is q') rq' _ Refl ->
            NeedCanStep (Is (RLet t (fillNeedCtx q' (shiftN (Succ (ctxDepth q')) t)))) (NDeref (Is q') rv rq')
    NForce (Is qRhs) rqRhs stT -> case needStepTarget t stT of
        Is t' -> case plugOuter Zero ts rhs qRhs qBody rqRhs rqBody Refl of
            PluggedOuter (Is q') rq' _ Refl ->
                NeedCanStep (Is (RLet t' (fillNeedCtx q' (RVar (ctxDepth q'))))) (NForce (Is q') rq' stT)

-- | Lift a 'NeedCanStep' of @wrapLets tail rhs@ into @wrapLets tail (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody))))@.
liftTailStep ::
    foreach (tl :: List RTerm) (rhs :: RTerm) (qBody :: NeedCtx) ->
    NeedCtxReady qBody ->
    NeedCanStep (wrapLets tl rhs) ->
    NeedCanStep (wrapLets tl (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody)))))
liftTailStep tl rhs qBody rqBody (NeedCanStep _ st) =
    case wrapLetsOuter tl rhs of
        Refl -> case wrapLetsOuter tl (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody)))) of
            Refl -> liftOuterStep (revAcc tl []) rhs qBody rqBody st

-- | A binding selected from a heap stack @hs@ at de Bruijn index @i@.
data HeapAt (hs :: List RTerm) (i :: Nat) (z :: RTerm) where
    HeapHere :: HeapAt (r : tl) Zero (closeHeap tl (flatten r))
    HeapThere :: HeapAt hs i z -> HeapAt (w : hs) (Succ i) z

-- | Shape of @closeHeap hs (flatten e)@ for inverting a single call-by-name step.
data HeapImages (hs :: List RTerm) (xs :: List RTerm) (ys :: List RTerm) where
    HINil :: HeapImages hs [] []
    HICons :: HeapImages hs xs ys -> HeapImages hs (x : xs) (closeHeap hs (flatten x) : ys)

data HeapShape (hs :: List RTerm) (e :: RTerm) (z :: RTerm) where
    HSFree :: HeapShape hs (RVar i) (RVar j)
    HSBound :: HeapAt hs i z -> HeapShape hs (RVar i) z
    HSLam :: HeapShape hs (RLam b) (RLam b')
    HSApp :: HeapShape hs (RApp f a) (RApp (closeHeap hs (flatten f)) a')
    HSBox :: HeapShape hs (RBox b) (RBox b')
    HSUnbox :: HeapShape hs (RUnbox f) (RUnbox (closeHeap hs (flatten f)))
    HSCoLam :: HeapShape hs (RCoLam b) (RCoLam b')
    HSCoApp :: HeapShape hs (RCoApp f) (RCoApp (closeHeap hs (flatten f)))
    HSCon :: HeapImages hs xs ys -> HeapShape hs (RCon d i ord xs) (RCon d i ord ys)
    HSCase :: HeapImages hs xs ys -> HeapShape hs (RCase f xs) (RCase (closeHeap hs (flatten f)) ys)
    HSCaseR :: HeapImages hs xs ys -> HeapShape hs (RCaseR f xs) (RCaseR (closeHeap hs (flatten f)) ys)
    HSLet :: HeapShape hs (RLet r b) (closeHeap hs (substRTerm Zero (flatten r) (flatten b)))
    HSFix :: HeapShape hs (RFix b) (RFix b')
    HSIntAdd :: HeapShape hs (RIntAdd w a b) (RIntAdd w (closeHeap hs (flatten a)) (closeHeap hs (flatten b)))
    HSCaseLit :: HeapShape hs (RCaseLit f ks as d) (RCaseLit (closeHeap hs (flatten f)) ks as' d')
    HSLit :: HeapShape hs (RLit l) (RLit l)
    HSAbsurd :: HeapShape hs RAbsurd RAbsurd

closeHeapListNil :: foreach (hs :: List RTerm) -> closeHeapList hs [] :~: []
closeHeapListNil [] = Refl
closeHeapListNil (_ : hs) = closeHeapListNil hs

-- | Substitute a term into @RVar@ and build its 'HeapShape' under the remaining heap.
closeHeapSubstImages ::
    foreach (hs :: List RTerm) (xs :: List RTerm) ->
    HeapImages hs xs (closeHeapList hs (flattenList xs))
closeHeapSubstImages hs [] = case closeHeapListNil hs of Refl -> HINil
closeHeapSubstImages hs (x : xs) =
    case closeHeapListCons hs (flatten x) (flattenList xs) of
        Refl -> HICons (closeHeapSubstImages hs xs)

closeHeapListCons ::
    foreach (hs :: List RTerm) (x :: RTerm) (xs :: List RTerm) ->
    closeHeapList hs (x : xs) :~: (closeHeap hs x : closeHeapList hs xs)
closeHeapListCons [] _ _ = Refl
closeHeapListCons (r : hs) x xs = closeHeapListCons hs (substRTerm Zero (flatten r) x) (substRTerms Zero (flatten r) xs)

-- | Close both operands under the same heap.
closeHeapIntAdd ::
    foreach (hs :: List RTerm) (w :: IntWidth) (a :: RTerm) (b :: RTerm) ->
    closeHeap hs (RIntAdd w a b) :~: RIntAdd w (closeHeap hs a) (closeHeap hs b)
closeHeapIntAdd [] _ _ _ = Refl
closeHeapIntAdd (r : hs) w a b = closeHeapIntAdd hs w (substRTerm Zero (flatten r) a) (substRTerm Zero (flatten r) b)

closeHeapApp :: foreach (hs :: List RTerm) (f :: RTerm) (a :: RTerm) -> closeHeap hs (RApp f a) :~: RApp (closeHeap hs f) (closeHeap hs a)
closeHeapApp [] _ _ = Refl
closeHeapApp (r : hs) f a = closeHeapApp hs (substRTerm Zero (flatten r) f) (substRTerm Zero (flatten r) a)

closeHeapUnbox :: foreach (hs :: List RTerm) (f :: RTerm) -> closeHeap hs (RUnbox f) :~: RUnbox (closeHeap hs f)
closeHeapUnbox [] _ = Refl
closeHeapUnbox (r : hs) f = closeHeapUnbox hs (substRTerm Zero (flatten r) f)

closeHeapCoApp :: foreach (hs :: List RTerm) (f :: RTerm) -> closeHeap hs (RCoApp f) :~: RCoApp (closeHeap hs f)
closeHeapCoApp [] _ = Refl
closeHeapCoApp (r : hs) f = closeHeapCoApp hs (substRTerm Zero (flatten r) f)

closeHeapCon :: foreach (hs :: List RTerm) (d :: Nat) (i :: Nat) (ord :: List SlotTag) (es :: List RTerm) -> closeHeap hs (RCon d i ord es) :~: RCon d i ord (closeHeapList hs es)
closeHeapCon [] _ _ _ _ = Refl
closeHeapCon (r : hs) d i ord es = closeHeapCon hs d i ord (substRTerms Zero (flatten r) es)

closeHeapCase :: foreach (hs :: List RTerm) (f :: RTerm) (as :: List RTerm) -> closeHeap hs (RCase f as) :~: RCase (closeHeap hs f) (closeHeapList hs as)
closeHeapCase [] _ _ = Refl
closeHeapCase (r : hs) f as = closeHeapCase hs (substRTerm Zero (flatten r) f) (substRTerms Zero (flatten r) as)

closeHeapCaseR :: foreach (hs :: List RTerm) (f :: RTerm) (as :: List RTerm) -> closeHeap hs (RCaseR f as) :~: RCaseR (closeHeap hs f) (closeHeapList hs as)
closeHeapCaseR [] _ _ = Refl
closeHeapCaseR (r : hs) f as = closeHeapCaseR hs (substRTerm Zero (flatten r) f) (substRTerms Zero (flatten r) as)

closeHeapCaseLit ::
    foreach (hs :: List RTerm) (f :: RTerm) (ks :: List PrimLit) (as :: List RTerm) (d :: RTerm) ->
    closeHeap hs (RCaseLit f ks as d) :~: RCaseLit (closeHeap hs f) ks (closeHeapListUnder hs as) (closeHeapUnder hs d)
closeHeapCaseLit [] _ _ _ _ = Refl
closeHeapCaseLit (r : hs) f ks as d =
    closeHeapCaseLit hs (substRTerm Zero (flatten r) f) ks (substRTerms (Succ Zero) (shiftRTerm Zero (flatten r)) as) (substRTerm (Succ Zero) (shiftRTerm Zero (flatten r)) d)

closeHeapUnder :: List RTerm -> RTerm -> RTerm
closeHeapUnder [] e = e
closeHeapUnder (r : hs) e = closeHeapUnder hs (substRTerm (Succ Zero) (shiftRTerm Zero (flatten r)) e)

closeHeapListUnder :: List RTerm -> List RTerm -> List RTerm
closeHeapListUnder [] es = es
closeHeapListUnder (r : hs) es = closeHeapListUnder hs (substRTerms (Succ Zero) (shiftRTerm Zero (flatten r)) es)

closeHeapLam :: foreach (hs :: List RTerm) (b :: RTerm) -> closeHeap hs (RLam b) :~: RLam (closeHeapUnder hs b)
closeHeapLam [] _ = Refl
closeHeapLam (r : hs) b = closeHeapLam hs (substRTerm (Succ Zero) (shiftRTerm Zero (flatten r)) b)

closeHeapBox :: foreach (hs :: List RTerm) (b :: RTerm) -> closeHeap hs (RBox b) :~: RBox (closeHeapUnder hs b)
closeHeapBox [] _ = Refl
closeHeapBox (r : hs) b = closeHeapBox hs (substRTerm (Succ Zero) (shiftRTerm Zero (flatten r)) b)

closeHeapCoLam :: foreach (hs :: List RTerm) (b :: RTerm) -> closeHeap hs (RCoLam b) :~: RCoLam (closeHeapUnder hs b)
closeHeapCoLam [] _ = Refl
closeHeapCoLam (r : hs) b = closeHeapCoLam hs (substRTerm (Succ Zero) (shiftRTerm Zero (flatten r)) b)

closeHeapFix :: foreach (hs :: List RTerm) (b :: RTerm) -> closeHeap hs (RFix b) :~: RFix (closeHeapUnder hs b)
closeHeapFix [] _ = Refl
closeHeapFix (r : hs) b = closeHeapFix hs (substRTerm (Succ Zero) (shiftRTerm Zero (flatten r)) b)

closeHeapLit :: foreach (hs :: List RTerm) (l :: PrimLit) -> closeHeap hs (RLit l) :~: RLit l
closeHeapLit [] _ = Refl
closeHeapLit (_ : hs) l = closeHeapLit hs l

closeHeapAbsurd :: foreach (hs :: List RTerm) -> closeHeap hs RAbsurd :~: RAbsurd
closeHeapAbsurd [] = Refl
closeHeapAbsurd (_ : hs) = closeHeapAbsurd hs

shapeVar :: foreach (hs :: List RTerm) (i :: Nat) -> HeapShape hs (RVar i) (closeHeap hs (RVar i))
shapeVar [] _ = HSFree
shapeVar (_ : _) Zero = HSBound HeapHere
shapeVar (_ : hs) (Succ i) = case shapeVar hs i of
    HSFree -> HSFree
    HSBound at -> HSBound (HeapThere at)

heapShape :: foreach (hs :: List RTerm) (e :: RTerm) -> HeapShape hs e (closeHeap hs (flatten e))
heapShape hs (RVar i) = shapeVar hs i
heapShape hs (RLam b) = case closeHeapLam hs (flatten b) of Refl -> HSLam
heapShape hs (RIntAdd w a b) = case closeHeapIntAdd hs w (flatten a) (flatten b) of Refl -> HSIntAdd
heapShape hs (RApp f a) = case closeHeapApp hs (flatten f) (flatten a) of Refl -> HSApp
heapShape hs (RBox b) = case closeHeapBox hs (flatten b) of Refl -> HSBox
heapShape hs (RUnbox f) = case closeHeapUnbox hs (flatten f) of Refl -> HSUnbox
heapShape hs (RCoLam b) = case closeHeapCoLam hs (flatten b) of Refl -> HSCoLam
heapShape hs (RCoApp f) = case closeHeapCoApp hs (flatten f) of Refl -> HSCoApp
heapShape hs (RCon d i ord es) = case closeHeapCon hs d i ord (flattenList es) of
    Refl -> HSCon (closeHeapSubstImages hs es)
heapShape hs (RCase f as) = case closeHeapCase hs (flatten f) (flattenList as) of
    Refl -> HSCase (closeHeapSubstImages hs as)
heapShape hs (RCaseR f as) = case closeHeapCaseR hs (flatten f) (flattenList as) of
    Refl -> HSCaseR (closeHeapSubstImages hs as)
heapShape _ (RLet _ _) = HSLet
heapShape hs (RFix b) = case closeHeapFix hs (flatten b) of Refl -> HSFix
heapShape hs (RCaseLit f ks as d) = case closeHeapCaseLit hs (flatten f) ks (flattenList as) (flatten d) of
    Refl -> HSCaseLit
heapShape hs (RLit l) = case closeHeapLit hs l of Refl -> HSLit
heapShape hs RAbsurd = case closeHeapAbsurd hs of Refl -> HSAbsurd

data OrigArm xs i where
    OrigArm :: Is alt -> Lookup xs i alt -> OrigArm xs i

origArmF :: foreach (xs :: List RTerm) -> HeapImages hs xs ys -> Lookup ys i y -> OrigArm xs i
origArmF [] HINil l = case l of {}
origArmF (x : _) (HICons _) LHere = OrigArm (Is x) LHere
origArmF (_ : xs) (HICons rest) (LThere l) = case origArmF xs rest l of
    OrigArm a hit -> OrigArm a (LThere hit)

-- | Result of searching for the first call-by-need action inside @core@ under heap @hs@.
data CoreAction (hs :: List RTerm) (core :: RTerm) where
    CALocal :: NeedCanStep core -> CoreAction hs core
    CALet :: Is r -> Is b -> RStep (closeHeap (r : hs) (flatten b)) out -> CoreAction hs (RLet r b)
    CADemand ::
        Is i ->
        Is q ->
        NeedCtxReady q ->
        ctxDepth q :~: Zero ->
        fillNeedCtx q (RVar i) :~: core ->
        HeapAt hs i z ->
        DemandedHeap z ->
        CoreAction hs core

data DemandedHeap z where
    DHStep :: RStep z out -> DemandedHeap z
    DHVal :: RValue z -> DemandedHeap z

data FieldAction (hs :: List RTerm) (ord :: List SlotTag) (es :: List RTerm) where
    FAReady :: FieldsReady RLit ord es -> FieldAction hs ord es
    FALift :: Is rhs -> Is fs -> LiftField ord es rhs fs -> FieldAction hs ord es
    FAStep :: Is fs -> FieldStep RLit NeedStep ord es fs -> FieldAction hs ord es
    FADemand ::
        Is i ->
        Is nf ->
        Is q ->
        NeedFieldReady ord nf ->
        NeedCtxReady q ->
        ctxDepth q :~: Zero ->
        fillNeedField nf (fillNeedCtx q (RVar i)) :~: es ->
        HeapAt hs i z ->
        DemandedHeap z ->
        FieldAction hs ord es

-- | Analyze a literal requirement in a strict constructor field under heap @hs@.
inspectLit ::
    foreach (hs :: List RTerm) (e :: RTerm) ->
    HeapShape hs e (RLit l) ->
    LitAction hs e l
inspectLit _ (RLit _) HSLit = LALit
inspectLit _ (RLet r b) HSLet = LALet (Is r) (Is b)
inspectLit _ (RVar i) (HSBound at) = LABound (Is i) at

data LitAction (hs :: List RTerm) (e :: RTerm) (l :: PrimLit) where
    LALit :: LitAction hs (RLit l) l
    LALet :: Is r -> Is b -> LitAction hs (RLet r b) l
    LABound :: Is i -> HeapAt hs i (RLit l) -> LitAction hs (RVar i) l

-- | Inspect ready primitive fields of a constructor under heap @hs@.
inspectReadyFields ::
    foreach (hs :: List RTerm) (ord :: List SlotTag) (es :: List RTerm) ->
    HeapImages hs es ys ->
    FieldsReady RLit ord ys ->
    FieldAction hs ord es
inspectReadyFields _ [] _ _ ReadyEnd = FAReady ReadyEnd
inspectReadyFields hs (_ : ord) (x : es) (HICons img) (ReadyPrim rest) = case inspectLit hs x (heapShape hs x) of
    LALit -> case inspectReadyFields hs ord es img rest of
        FAReady r -> FAReady (ReadyPrim r)
        FALift rhs (Is fs) lf -> FALift rhs (Is (x : fs)) (LFAfterPrim lf)
        FAStep (Is fs) st -> FAStep (Is (x : fs)) (FieldPastPrim st)
        FADemand i (Is nf) q rnf rq d0 Refl at dem ->
            case x of
                RLit l -> FADemand i (Is (NFAfterPrim l nf)) q (NFRAfterPrim rnf) rq d0 Refl at dem
    LALet (Is r) (Is b) -> FALift (Is r) (Is (b : shiftRTerms Zero es)) LFHere
    LABound i at -> FADemand i (Is (NFHere es)) (Is NCHole) NFRHere NCRHole Refl Refl at (DHVal RVLit)
inspectReadyFields hs (_ : ord) (x : es) (HICons img) (ReadyLazy t rest) = case inspectReadyFields hs ord es img rest of
    FAReady r -> FAReady (ReadyLazy t r)
    FALift rhs (Is fs) lf -> FALift rhs (Is (shiftRTerm Zero x : fs)) (LFAfterLazy t lf)
    FAStep (Is fs) st -> FAStep (Is (x : fs)) (FieldPastLazy t st)
    FADemand i (Is nf) q rnf rq d0 Refl at dem ->
        FADemand i (Is (NFAfterLazy x nf)) q (NFRAfterLazy t rnf) rq d0 Refl at dem
inspectReadyFields hs (_ : ord) es img (ReadyErased t rest) = case inspectReadyFields hs ord es img rest of
    FAReady r -> FAReady (ReadyErased t r)
    FALift rhs fs lf -> FALift rhs fs (LFAfterErased t lf)
    FAStep fs st -> FAStep fs (FieldPastErased t st)
    FADemand i (Is nf) q rnf rq d0 Refl at dem ->
        FADemand i (Is (NFAfterErased nf)) q (NFRAfterErased t rnf) rq d0 Refl at dem

-- | Inspect a stepping strict constructor field under heap @hs@.
inspectStepFields ::
    foreach (hs :: List RTerm) (ord :: List SlotTag) (es :: List RTerm) ->
    HeapImages hs es ys ->
    FieldStep RLit RStep ord ys zs ->
    FieldAction hs ord es
inspectStepFields hs (_ : _) (x : es) (HICons _) (FieldHere st) = case x of
    RLet r b -> FALift (Is r) (Is (b : shiftRTerms Zero es)) LFHere
    _ -> case inspectCore hs x (heapShape hs x) st of
        CALocal (NeedCanStep (Is x') st') -> FAStep (Is (x' : es)) (FieldHere st')
        CADemand i q rq d0 Refl at dem -> FADemand i (Is (NFHere es)) q NFRHere rq d0 Refl at dem
inspectStepFields hs (_ : ord) (x : es) (HICons img) (FieldPastPrim st) = case inspectLit hs x (heapShape hs x) of
    LALit -> case inspectStepFields hs ord es img st of
        FAReady r -> FAReady (ReadyPrim r)
        FALift rhs (Is fs) lf -> FALift rhs (Is (x : fs)) (LFAfterPrim lf)
        FAStep (Is fs) st' -> FAStep (Is (x : fs)) (FieldPastPrim st')
        FADemand i (Is nf) q rnf rq d0 Refl at dem ->
            case x of
                RLit l -> FADemand i (Is (NFAfterPrim l nf)) q (NFRAfterPrim rnf) rq d0 Refl at dem
    LALet (Is r) (Is b) -> FALift (Is r) (Is (b : shiftRTerms Zero es)) LFHere
    LABound i at -> FADemand i (Is (NFHere es)) (Is NCHole) NFRHere NCRHole Refl Refl at (DHVal RVLit)
inspectStepFields hs (_ : ord) (x : es) (HICons img) (FieldPastLazy t st) = case inspectStepFields hs ord es img st of
    FAReady r -> FAReady (ReadyLazy t r)
    FALift rhs (Is fs) lf -> FALift rhs (Is (shiftRTerm Zero x : fs)) (LFAfterLazy t lf)
    FAStep (Is fs) st' -> FAStep (Is (x : fs)) (FieldPastLazy t st')
    FADemand i (Is nf) q rnf rq d0 Refl at dem ->
        FADemand i (Is (NFAfterLazy x nf)) q (NFRAfterLazy t rnf) rq d0 Refl at dem
inspectStepFields hs (_ : ord) es img (FieldPastErased t st) = case inspectStepFields hs ord es img st of
    FAReady r -> FAReady (ReadyErased t r)
    FALift rhs fs lf -> FALift rhs fs (LFAfterErased t lf)
    FAStep fs st' -> FAStep fs (FieldPastErased t st')
    FADemand i (Is nf) q rnf rq d0 Refl at dem ->
        FADemand i (Is (NFAfterErased nf)) q (NFRAfterErased t rnf) rq d0 Refl at dem

-- | Inspect a non-'RLet' core term under heap @hs@ to locate the first call-by-need action.
inspectCore ::
    foreach (hs :: List RTerm) (e :: RTerm) ->
    HeapShape hs e z ->
    RStep z out ->
    CoreAction hs e
inspectCore _ (RVar _) HSFree st = case st of {}
inspectCore _ (RVar i) (HSBound at) st = CADemand (Is i) (Is NCHole) NCRHole Refl Refl at (DHStep st)
inspectCore _ (RLam _) HSLam st = case st of {}
inspectCore _ (RBox _) HSBox st = case st of {}
inspectCore _ (RCoLam _) HSCoLam st = case st of {}
inspectCore _ (RLit _) HSLit st = case st of {}
inspectCore _ RAbsurd HSAbsurd st = case st of {}
inspectCore _ (RFix b) HSFix _ = CALocal (NeedCanStep (Is (RLet (RFix b) b)) NFix)
inspectCore _ (RLet r b) HSLet st = CALet (Is r) (Is b) st
inspectCore hs (RApp f a) HSApp st = case f of
    RLam b -> CALocal (NeedCanStep (Is (RLet a b)) NBeta)
    RLet r g -> CALocal (NeedCanStep (Is (RLet r (RApp g (shiftRTerm Zero a)))) NLiftApp)
    _ -> case st of
        RSBeta -> case heapShape hs f of
            HSBound at -> case f of
                RVar i -> CADemand (Is i) (Is (NCApp NCHole a)) (NCRApp NCRHole) Refl Refl at (DHVal RVLam)
        RSAppL st' -> case inspectCore hs f (heapShape hs f) st' of
            CALocal (NeedCanStep (Is f') nst) -> CALocal (NeedCanStep (Is (RApp f' a)) (NAppL nst))
            CADemand i (Is q) rq d0 Refl at dem -> CADemand i (Is (NCApp q a)) (NCRApp rq) d0 Refl at dem
inspectCore hs (RUnbox f) HSUnbox st = case f of
    RBox b -> CALocal (NeedCanStep (Is (substRTerm Zero RAbsurd b)) NUnbox)
    RLet r g -> CALocal (NeedCanStep (Is (RLet r (RUnbox g))) NLiftUnbox)
    _ -> case st of
        RSUnbox -> case heapShape hs f of
            HSBound at -> case f of
                RVar i -> CADemand (Is i) (Is (NCUnbox NCHole)) (NCRUnbox NCRHole) Refl Refl at (DHVal RVBox)
        RSUnboxCong st' -> case inspectCore hs f (heapShape hs f) st' of
            CALocal (NeedCanStep (Is f') nst) -> CALocal (NeedCanStep (Is (RUnbox f')) (NUnboxCong nst))
            CADemand i (Is q) rq d0 Refl at dem -> CADemand i (Is (NCUnbox q)) (NCRUnbox rq) d0 Refl at dem
inspectCore hs (RCoApp f) HSCoApp st = case f of
    RCoLam b -> CALocal (NeedCanStep (Is (substRTerm Zero RAbsurd b)) NCoBeta)
    RLet r g -> CALocal (NeedCanStep (Is (RLet r (RCoApp g))) NLiftCoApp)
    _ -> case st of
        RSCoBeta -> case heapShape hs f of
            HSBound at -> case f of
                RVar i -> CADemand (Is i) (Is (NCCoApp NCHole)) (NCRCoApp NCRHole) Refl Refl at (DHVal RVCoLam)
        RSCoAppCong st' -> case inspectCore hs f (heapShape hs f) st' of
            CALocal (NeedCanStep (Is f') nst) -> CALocal (NeedCanStep (Is (RCoApp f')) (NCoAppCong nst))
            CADemand i (Is q) rq d0 Refl at dem -> CADemand i (Is (NCCoApp q)) (NCRCoApp rq) d0 Refl at dem
inspectCore hs (RCase f alts) (HSCase imgAlts) st = case f of
    RLet r g -> CALocal (NeedCanStep (Is (RLet r (RCase g (shiftRTerms Zero alts)))) NLiftCase)
    _ -> case st of
        RSCaseScrut st' -> case inspectCore hs f (heapShape hs f) st' of
            CALocal (NeedCanStep (Is f') nst) -> CALocal (NeedCanStep (Is (RCase f' alts)) (NCaseScrut nst))
            CADemand i (Is q) rq d0 Refl at dem -> CADemand i (Is (NCCase q alts)) (NCRCase rq) d0 Refl at dem
        RSCase ready hit -> case heapShape hs f of
            HSBound at -> case f of
                RVar i -> CADemand (Is i) (Is (NCCase NCHole alts)) (NCRCase NCRHole) Refl Refl at (DHVal (RVCon ready))
            HSCon imgEs -> case f of
                RCon d i ord es -> case inspectReadyFields hs ord es imgEs ready of
                    FAReady r -> case origArmF alts imgAlts hit of
                        OrigArm (Is alt) origHit -> CALocal (NeedCanStep (Is (rApplyOrd ord alt es)) (NCase r origHit))
                    FALift (Is r) (Is fs) lf -> CALocal (NeedCanStep (Is (RCase (RLet r (RCon d i ord fs)) alts)) (NCaseScrut (NLiftConField lf)))
                    FAStep (Is fs) fstep -> CALocal (NeedCanStep (Is (RCase (RCon d i ord fs) alts)) (NCaseScrut (NConField fstep)))
                    FADemand idx (Is nf) (Is q) rnf rq d0 Refl at dem ->
                        CADemand idx (Is (NCCase (NCCon d i ord nf q) alts)) (NCRCase (NCRCon rnf rq)) d0 Refl at dem
inspectCore hs (RCaseR f alts) (HSCaseR imgAlts) st = case f of
    RLet r g -> CALocal (NeedCanStep (Is (RLet r (RCaseR g (shiftRTerms Zero alts)))) NLiftCaseR)
    _ -> case st of
        RSCaseRScrut st' -> case inspectCore hs f (heapShape hs f) st' of
            CALocal (NeedCanStep (Is f') nst) -> CALocal (NeedCanStep (Is (RCaseR f' alts)) (NCaseRScrut nst))
            CADemand i (Is q) rq d0 Refl at dem -> CADemand i (Is (NCCaseR q alts)) (NCRCaseR rq) d0 Refl at dem
        RSCaseR ready hit -> case heapShape hs f of
            HSBound at -> case f of
                RVar i -> CADemand (Is i) (Is (NCCaseR NCHole alts)) (NCRCaseR NCRHole) Refl Refl at (DHVal (RVCon ready))
            HSCon imgEs -> case f of
                RCon d i ord es -> case inspectReadyFields hs ord es imgEs ready of
                    FAReady r -> case origArmF alts imgAlts hit of
                        OrigArm (Is alt) origHit -> CALocal (NeedCanStep (Is (RCoApp (rApplyOrd ord alt es))) (NCaseR r origHit))
                    FALift (Is r) (Is fs) lf -> CALocal (NeedCanStep (Is (RCaseR (RLet r (RCon d i ord fs)) alts)) (NCaseRScrut (NLiftConField lf)))
                    FAStep (Is fs) fstep -> CALocal (NeedCanStep (Is (RCaseR (RCon d i ord fs) alts)) (NCaseRScrut (NConField fstep)))
                    FADemand idx (Is nf) (Is q) rnf rq d0 Refl at dem ->
                        CADemand idx (Is (NCCaseR (NCCon d i ord nf q) alts)) (NCRCaseR (NCRCon rnf rq)) d0 Refl at dem
inspectCore hs (RIntAdd w a b) HSIntAdd st = case st of
    RSIntAddLeft sa -> case a of
        RLet e q -> CALocal (NeedCanStep (Is (RLet e (RIntAdd w q (shiftRTerm Zero b)))) NLiftIntAddLeft)
        _ -> case inspectCore hs a (heapShape hs a) sa of
            CALocal (NeedCanStep (Is a') s) -> CALocal (NeedCanStep (Is (RIntAdd w a' b)) (NIntAddLeft s))
            CADemand i (Is q) rq d0 Refl at dem -> CADemand i (Is (NCIntAddLeft w q b)) (NCRIntAddLeft rq) d0 Refl at dem
    RSIntAddRight sb -> case inspectLit hs a (heapShape hs a) of
        LALet (Is e) (Is q) -> CALocal (NeedCanStep (Is (RLet e (RIntAdd w q (shiftRTerm Zero b)))) NLiftIntAddLeft)
        LABound i at -> CADemand i (Is (NCIntAddLeft w NCHole b)) (NCRIntAddLeft NCRHole) Refl Refl at (DHVal RVLit)
        LALit -> case a of
            RLit (LInt x) -> case b of
                RLet e q -> CALocal (NeedCanStep (Is (RLet e (RIntAdd w a q))) NLiftIntAddRight)
                _ -> case inspectCore hs b (heapShape hs b) sb of
                    CALocal (NeedCanStep (Is b') s) -> CALocal (NeedCanStep (Is (RIntAdd w a b')) (NIntAddRight s))
                    CADemand i (Is q) rq d0 Refl at dem -> CADemand i (Is (NCIntAddRight w x q)) (NCRIntAddRight rq) d0 Refl at dem
    RSIntAddValues -> case inspectLit hs a (heapShape hs a) of
        LALet (Is e) (Is q) -> CALocal (NeedCanStep (Is (RLet e (RIntAdd w q (shiftRTerm Zero b)))) NLiftIntAddLeft)
        LABound i at -> CADemand i (Is (NCIntAddLeft w NCHole b)) (NCRIntAddLeft NCRHole) Refl Refl at (DHVal RVLit)
        LALit -> case a of
            RLit (LInt x) -> case inspectLit hs b (heapShape hs b) of
                LALet (Is e) (Is q) -> CALocal (NeedCanStep (Is (RLet e (RIntAdd w a q))) NLiftIntAddRight)
                LABound i at -> CADemand i (Is (NCIntAddRight w x NCHole)) (NCRIntAddRight NCRHole) Refl Refl at (DHVal RVLit)
                LALit -> case b of
                    RLit (LInt y) -> CALocal (NeedCanStep (Is (RLit (LInt (addMachineInt w x y)))) NIntAddValues)
inspectCore hs (RCaseLit f keys arms def) HSCaseLit st = case f of
    RLit l -> CALocal (NeedCanStep (Is (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def))) NCaseLit)
    RLet r g -> CALocal (NeedCanStep (Is (RLet r (RCaseLit g keys (shiftRTerms (Succ Zero) arms) (shiftRTerm (Succ Zero) def)))) NLiftCaseLit)
    _ -> case st of
        RSCaseLitScrut st' -> case inspectCore hs f (heapShape hs f) st' of
            CALocal (NeedCanStep (Is f') nst) -> CALocal (NeedCanStep (Is (RCaseLit f' keys arms def)) (NCaseLitScrut nst))
            CADemand i (Is q) rq d0 Refl at dem -> CADemand i (Is (NCCaseLit q keys arms def)) (NCRCaseLit rq) d0 Refl at dem
        RSLitCase -> case inspectLit hs f (heapShape hs f) of
            LABound i at -> CADemand i (Is (NCCaseLit NCHole keys arms def)) (NCRCaseLit NCRHole) Refl Refl at (DHVal RVLit)
inspectCore hs (RCon d i ord es) (HSCon imgEs) (RSConField fs) =
    case inspectStepFields hs ord es imgEs fs of
        FAReady r -> case fieldReadyNoStepHeap hs ord es r imgEs fs of {}
        FALift (Is r) (Is es') lf -> CALocal (NeedCanStep (Is (RLet r (RCon d i ord es'))) (NLiftConField lf))
        FAStep (Is es') fstep -> CALocal (NeedCanStep (Is (RCon d i ord es')) (NConField fstep))
        FADemand idx (Is nf) (Is q) rnf rq d0 Refl at dem ->
            CADemand idx (Is (NCCon d i ord nf q)) (NCRCon rnf rq) d0 Refl at dem

fieldReadyNoStepHeap ::
    foreach (hs :: List RTerm) (ord :: List SlotTag) (es :: List RTerm) ->
    FieldsReady RLit ord es ->
    HeapImages hs es ys ->
    FieldStep RLit RStep ord ys zs ->
    Absurd
fieldReadyNoStepHeap _ [] [] ReadyEnd HINil st = case st of {}
fieldReadyNoStepHeap hs (_ : _) (RLit l : _) (ReadyPrim _) (HICons _) (FieldHere st) =
    case closeHeapLit hs l of Refl -> case st of {}
fieldReadyNoStepHeap hs (_ : ord) (RLit _ : es) (ReadyPrim r) (HICons img) (FieldPastPrim st) =
    fieldReadyNoStepHeap hs ord es r img st
fieldReadyNoStepHeap hs (_ : ord) (_ : es) (ReadyLazy _ r) (HICons img) (FieldPastLazy _ st) =
    fieldReadyNoStepHeap hs ord es r img st
fieldReadyNoStepHeap hs (_ : ord) es (ReadyErased _ r) img (FieldPastErased _ st) =
    fieldReadyNoStepHeap hs ord es r img st
fieldReadyNoStepHeap _ (_ : _) (RLit _ : _) (ReadyPrim _) (HICons _) (FieldPastLazy l _) = case l of {}
fieldReadyNoStepHeap _ (_ : _) (RLit _ : _) (ReadyPrim _) (HICons _) (FieldPastErased e _) = case e of {}
fieldReadyNoStepHeap _ (_ : _) (_ : _) (ReadyLazy l _) _ (FieldPastErased e _) = disjointFields e l
fieldReadyNoStepHeap _ (_ : _) es (ReadyErased e _) _ (FieldPastLazy l _) = disjointFields e l
fieldReadyNoStepHeap _ (_ : _) (_ : _) (ReadyLazy l _) _ (FieldHere _) = case l of {}
fieldReadyNoStepHeap _ (_ : _) (_ : _) (ReadyLazy l _) _ (FieldPastPrim _) = case l of {}
fieldReadyNoStepHeap _ (_ : _) es (ReadyErased e _) _ (FieldHere _) = case e of {}
fieldReadyNoStepHeap _ (_ : _) es (ReadyErased e _) _ (FieldPastPrim _) = case e of {}

-- | Classify a heap-bound term @rhs@ whose @closeHeap tl (flatten rhs)@ is already an 'RValue'.
inspectHeapValue ::
    foreach (tl :: List RTerm) (rhs :: RTerm) ->
    HeapShape tl rhs z ->
    RValue z ->
    HeapValAction tl rhs
inspectHeapValue _ (RLam _) HSLam _ = HVVal RVLam
inspectHeapValue _ (RBox _) HSBox _ = HVVal RVBox
inspectHeapValue _ (RCoLam _) HSCoLam _ = HVVal RVCoLam
inspectHeapValue _ (RLit _) HSLit _ = HVVal RVLit
inspectHeapValue _ (RLet e1 e2) HSLet _ = HVLet (Is e1) (Is e2)
inspectHeapValue _ (RVar i) (HSBound at) rv = HVDemand (Is i) (Is NCHole) NCRHole Refl Refl at rv
inspectHeapValue _ (RVar _) HSFree rv = case rv of {}
inspectHeapValue _ (RIntAdd _ _ _) HSIntAdd rv = case rv of {}
inspectHeapValue _ (RApp _ _) HSApp rv = case rv of {}
inspectHeapValue _ (RUnbox _) HSUnbox rv = case rv of {}
inspectHeapValue _ (RCoApp _) HSCoApp rv = case rv of {}
inspectHeapValue _ (RCase _ _) (HSCase _) rv = case rv of {}
inspectHeapValue _ (RCaseR _ _) (HSCaseR _) rv = case rv of {}
inspectHeapValue _ (RFix _) HSFix rv = case rv of {}
inspectHeapValue _ (RCaseLit _ _ _ _) HSCaseLit rv = case rv of {}
inspectHeapValue _ RAbsurd HSAbsurd rv = case rv of {}
inspectHeapValue tl (RCon d i ord es) (HSCon imgEs) (RVCon ready) =
    case inspectReadyFields tl ord es imgEs ready of
        FAReady r -> HVVal (RVCon r)
        FALift (Is r) (Is fs) lf -> HVStep (NeedCanStep (Is (RLet r (RCon d i ord fs))) (NLiftConField lf))
        FAStep (Is fs) fstep -> HVStep (NeedCanStep (Is (RCon d i ord fs)) (NConField fstep))
        FADemand idx (Is nf) (Is q) rnf rq d0 Refl at dem -> case dem of
            DHVal rv -> HVDemand idx (Is (NCCon d i ord nf q)) (NCRCon rnf rq) d0 Refl at rv
            DHStep st -> HVStepDemand idx (Is (NCCon d i ord nf q)) (NCRCon rnf rq) d0 Refl at st

data HeapValAction (tl :: List RTerm) (rhs :: RTerm) where
    HVVal :: RValue rhs -> HeapValAction tl rhs
    HVLet :: Is e1 -> Is e2 -> HeapValAction tl (RLet e1 e2)
    HVStep :: NeedCanStep rhs -> HeapValAction tl rhs
    HVDemand ::
        Is i ->
        Is q ->
        NeedCtxReady q ->
        ctxDepth q :~: Zero ->
        fillNeedCtx q (RVar i) :~: rhs ->
        HeapAt tl i z ->
        RValue z ->
        HeapValAction tl rhs
    HVStepDemand ::
        Is i ->
        Is q ->
        NeedCtxReady q ->
        ctxDepth q :~: Zero ->
        fillNeedCtx q (RVar i) :~: rhs ->
        HeapAt tl i z ->
        RStep z out ->
        HeapValAction tl rhs

-- | Size measure on 'RLet' spines (every term has size at least 1).
letSize :: RTerm -> Nat
letSize (RLet r b) = Succ (plus (letSize r) (letSize b))
letSize _ = Succ Zero

-- | Total 'letSize' across all bindings in a heap stack.
heapLetSize :: List RTerm -> Nat
heapLetSize [] = Zero
heapLetSize (r : hs) = plus (letSize r) (heapLetSize hs)

letSizePos :: foreach (e :: RTerm) -> LTNat Zero (letSize e)
letSizePos (RLet _ _) = LESucc LEZero
letSizePos (RVar _) = LESucc LEZero
letSizePos (RLam _) = LESucc LEZero
letSizePos (RIntAdd _ _ _) = LESucc LEZero
letSizePos (RApp _ _) = LESucc LEZero
letSizePos (RBox _) = LESucc LEZero
letSizePos (RUnbox _) = LESucc LEZero
letSizePos (RCoLam _) = LESucc LEZero
letSizePos (RCoApp _) = LESucc LEZero
letSizePos (RCon _ _ _ _) = LESucc LEZero
letSizePos (RCase _ _) = LESucc LEZero
letSizePos (RCaseR _ _) = LESucc LEZero
letSizePos (RFix _) = LESucc LEZero
letSizePos (RCaseLit _ _ _ _) = LESucc LEZero
letSizePos (RLit _) = LESucc LEZero
letSizePos RAbsurd = LESucc LEZero

ltPlusPos :: foreach (a :: Nat) (b :: Nat) -> LTNat Zero b -> LTNat a (plus a b)
ltPlusPos a _ = ltAddR a

-- | Track size inequality directly on 'WrappedCtx'.
data WrappedCtxB (hs :: List RTerm) (i :: Nat) (core :: RTerm) (z :: RTerm) where
    WrappedCtxB ::
        Is tl ->
        Is rhs ->
        Is q ->
        NeedCtxReady q ->
        wrapLets tl (RLet rhs (fillNeedCtx q (RVar (ctxDepth q)))) :~: wrapLets hs core ->
        closeHeap tl (flatten rhs) :~: z ->
        LE (plus (heapLetSize tl) (letSize rhs)) (heapLetSize hs) ->
        WrappedCtxB hs i core z

wrapAtBound ::
    foreach (hs :: List RTerm) (i :: Nat) (q :: NeedCtx) ->
    NeedCtxReady q ->
    HeapAt hs i z ->
    WrappedCtxB hs i (fillNeedCtx q (RVar (plus i (ctxDepth q)))) z
wrapAtBound (rhs : tl) Zero q rq HeapHere =
    case plusComm (letSize rhs) (heapLetSize tl) of
        Refl -> WrappedCtxB (Is tl) (Is rhs) (Is q) rq Refl Refl (leRefl (plus (letSize rhs) (heapLetSize tl)))
wrapAtBound (w : hs) (Succ i) q rq (HeapThere at) =
    case plusSuccR i (ctxDepth q) of
        Refl -> case wrapAtBound hs i (NCLet w q) (NCRLet rq) at of
            WrappedCtxB (Is tl) (Is rhs) q' rq' eq1 eq2 le ->
                WrappedCtxB (Is tl) (Is rhs) q' rq' eq1 eq2 (leTrans le (leAddL (letSize w) (heapLetSize hs)))

-- | Bound-indexed resolution of a demanded heap binding @rhs@ in suffix @tl@.
resolveDemandedBound ::
    foreach (n :: Nat) (tl :: List RTerm) (rhs :: RTerm) (qBody :: NeedCtx) ->
    LE (plus (heapLetSize tl) (letSize rhs)) n ->
    NeedCtxReady qBody ->
    DemandedHeap (closeHeap tl (flatten rhs)) ->
    NeedCanStep (wrapLets tl (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody)))))
resolveDemandedBound n tl rhs qBody bound rqBody (DHStep rsRhs) =
    liftTailStep tl rhs qBody rqBody (progressStackBound n tl rhs bound rsRhs)
resolveDemandedBound n tl rhs qBody bound rqBody (DHVal rvRhs) =
    case inspectHeapValue tl rhs (heapShape tl rhs) rvRhs of
        HVVal rv ->
            liftNeedLets tl (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody)))) (NeedCanStep (Is (RLet rhs (fillNeedCtx qBody (shiftN (Succ (ctxDepth qBody)) rhs)))) (NDeref (Is qBody) rv rqBody))
        HVLet (Is e1) (Is e2) ->
            liftNeedLets
                tl
                (RLet (RLet e1 e2) (fillNeedCtx qBody (RVar (ctxDepth qBody))))
                (NeedCanStep (Is (RLet e1 (RLet e2 (shiftRTerm (Succ Zero) (fillNeedCtx qBody (RVar (ctxDepth qBody))))))) NLiftLet)
        HVStep (NeedCanStep (Is rhs') st) ->
            liftNeedLets
                tl
                (RLet rhs (fillNeedCtx qBody (RVar (ctxDepth qBody))))
                (NeedCanStep (Is (RLet rhs' (fillNeedCtx qBody (RVar (ctxDepth qBody))))) (NForce (Is qBody) rqBody st))
        HVDemand (Is i) (Is qInner) rqInner d0 Refl at rv ->
            case plusZeroR i of
                Refl -> case d0 of
                    Refl -> case wrapAtBound tl i qInner rqInner at of
                        WrappedCtxB (Is tl2) (Is rhs2) (Is q2) rq2 eq2 Refl le2 ->
                            case n of
                                Zero -> case notLtZero (ltLeTrans (ltLeTrans (LESucc le2) (ltPlusPos (heapLetSize tl) (letSize rhs) (letSizePos rhs))) bound) of {}
                                Succ n' -> case eq2 of
                                    Refl ->
                                        liftTailStep
                                            tl
                                            rhs
                                            qBody
                                            rqBody
                                            (resolveDemandedBound n' tl2 rhs2 q2 (ltSuccToLe (ltLeTrans (ltLeTrans (LESucc le2) (ltPlusPos (heapLetSize tl) (letSize rhs) (letSizePos rhs))) bound)) rq2 (DHVal rv))
        HVStepDemand (Is i) (Is qInner) rqInner d0 Refl at st ->
            case plusZeroR i of
                Refl -> case d0 of
                    Refl -> case wrapAtBound tl i qInner rqInner at of
                        WrappedCtxB (Is tl2) (Is rhs2) (Is q2) rq2 eq2 Refl le2 ->
                            case n of
                                Zero -> case notLtZero (ltLeTrans (ltLeTrans (LESucc le2) (ltPlusPos (heapLetSize tl) (letSize rhs) (letSizePos rhs))) bound) of {}
                                Succ n' -> case eq2 of
                                    Refl ->
                                        liftTailStep
                                            tl
                                            rhs
                                            qBody
                                            rqBody
                                            (resolveDemandedBound n' tl2 rhs2 q2 (ltSuccToLe (ltLeTrans (ltLeTrans (LESucc le2) (ltPlusPos (heapLetSize tl) (letSize rhs) (letSizePos rhs))) bound)) rq2 (DHStep st))

-- | Stack-indexed call-by-need progress bounded by @heapLetSize hs + letSize core@.
progressStackBound ::
    foreach (n :: Nat) (hs :: List RTerm) (core :: RTerm) ->
    LE (plus (heapLetSize hs) (letSize core)) n ->
    RStep (closeHeap hs (flatten core)) out ->
    NeedCanStep (wrapLets hs core)
progressStackBound n hs (RLet r b) bound rs =
    case plusSuccR (heapLetSize hs) (plus (letSize r) (letSize b)) of
        Refl -> case plusComm (letSize r) (heapLetSize hs) of
            Refl -> case plusAssoc (heapLetSize hs) (letSize r) (letSize b) of
                Refl -> case n of
                    Zero -> case bound of {}
                    Succ n' -> case bound of
                        LESucc bound' -> progressStackBound n' (r : hs) b bound' rs
progressStackBound n hs core bound rs = case inspectCore hs core (heapShape hs core) rs of
    CALocal st -> liftNeedLets hs core st
    CADemand (Is i) (Is q) rq d0 Refl at dem ->
        case plusZeroR i of
            Refl -> case d0 of
                Refl -> case wrapAtBound hs i q rq at of
                    WrappedCtxB (Is tl) (Is rhs) (Is qBody) rqBody Refl Refl leSub ->
                        case n of
                            Zero -> case notLtZero (ltLeTrans (ltLeTrans (LESucc leSub) (ltPlusPos (heapLetSize hs) (letSize core) (letSizePos core))) bound) of {}
                            Succ n' ->
                                resolveDemandedBound
                                    n'
                                    tl
                                    rhs
                                    qBody
                                    (ltSuccToLe (ltLeTrans (ltLeTrans (LESucc leSub) (ltPlusPos (heapLetSize hs) (letSize core) (letSizePos core))) bound))
                                    rqBody
                                    dem

-- | Call-by-need progress: whenever @flatten e@ takes a call-by-name step, @e@ takes a call-by-need step.
needProgress :: foreach (e :: RTerm) -> RStep (flatten e) out -> NeedCanStep e
needProgress e rs = progressStackBound (letSize e) [] e (leRefl (letSize e)) rs

-- | Result of analyzing a term whose flattening is already an 'RValue'.
data NeedValProgress (e :: RTerm) where
    NVPVal :: Answer e -> NeedValProgress e
    NVPStep :: NeedCanStep e -> NeedValProgress e

-- | Wrap an 'Answer' core under a stack of 'RLet' bindings.
answerWrapLets :: foreach (hs :: List RTerm) (core :: RTerm) -> Answer core -> Answer (wrapLets hs core)
answerWrapLets [] _ ans = ans
answerWrapLets (r : hs) core ans = answerWrapLets hs (RLet r core) (AnsLet ans)

-- | Stack-indexed value progress bounded by @heapLetSize hs + letSize core@.
progressValStackBound ::
    foreach (n :: Nat) (hs :: List RTerm) (core :: RTerm) ->
    LE (plus (heapLetSize hs) (letSize core)) n ->
    RValue (closeHeap hs (flatten core)) ->
    NeedValProgress (wrapLets hs core)
progressValStackBound n hs (RLet r b) bound rv =
    case plusSuccR (heapLetSize hs) (plus (letSize r) (letSize b)) of
        Refl -> case plusComm (letSize r) (heapLetSize hs) of
            Refl -> case plusAssoc (heapLetSize hs) (letSize r) (letSize b) of
                Refl -> case n of
                    Zero -> case bound of {}
                    Succ n' -> case bound of
                        LESucc bound' -> progressValStackBound n' (r : hs) b bound' rv
progressValStackBound n hs core bound rv = case inspectHeapValue hs core (heapShape hs core) rv of
    HVVal rvCore -> NVPVal (answerWrapLets hs core (AnsVal rvCore))
    HVStep st -> NVPStep (liftNeedLets hs core st)
    HVDemand (Is i) (Is q) rq d0 Refl at rvDem ->
        case plusZeroR i of
            Refl -> case d0 of
                Refl -> case wrapAtBound hs i q rq at of
                    WrappedCtxB (Is tl) (Is rhs) (Is qBody) rqBody Refl Refl leSub ->
                        case n of
                            Zero -> case notLtZero (ltLeTrans (ltLeTrans (LESucc leSub) (ltPlusPos (heapLetSize hs) (letSize core) (letSizePos core))) bound) of {}
                            Succ n' ->
                                NVPStep
                                    ( resolveDemandedBound
                                        n'
                                        tl
                                        rhs
                                        qBody
                                        (ltSuccToLe (ltLeTrans (ltLeTrans (LESucc leSub) (ltPlusPos (heapLetSize hs) (letSize core) (letSizePos core))) bound))
                                        rqBody
                                        (DHVal rvDem)
                                    )
    HVStepDemand (Is i) (Is q) rq d0 Refl at stDem ->
        case plusZeroR i of
            Refl -> case d0 of
                Refl -> case wrapAtBound hs i q rq at of
                    WrappedCtxB (Is tl) (Is rhs) (Is qBody) rqBody Refl Refl leSub ->
                        case n of
                            Zero -> case notLtZero (ltLeTrans (ltLeTrans (LESucc leSub) (ltPlusPos (heapLetSize hs) (letSize core) (letSizePos core))) bound) of {}
                            Succ n' ->
                                NVPStep
                                    ( resolveDemandedBound
                                        n'
                                        tl
                                        rhs
                                        qBody
                                        (ltSuccToLe (ltLeTrans (ltLeTrans (LESucc leSub) (ltPlusPos (heapLetSize hs) (letSize core) (letSizePos core))) bound))
                                        rqBody
                                        (DHStep stDem)
                                    )

-- | Value progress: when @flatten e@ is an 'RValue', @e@ is either an 'Answer' or takes a 'NeedStep'.
needProgressValue :: foreach (e :: RTerm) -> RValue (flatten e) -> NeedValProgress e
needProgressValue e rv = progressValStackBound (letSize e) [] e (leRefl (letSize e)) rv
