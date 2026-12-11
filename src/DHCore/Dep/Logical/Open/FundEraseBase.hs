{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The common parts of the binary fundamental lemma for erasure (step
13b-5b): related closing substitutions, the result at one pair of
substitutions, and the eliminators of the binary relation. See Note [The
binary fundamental lemma].
-}
module DHCore.Dep.Logical.Open.FundEraseBase (
    RelPart (..),
    RelSub (..),
    relSubToSubOk,
    relSubVar,
    RelRes,
    FundE (..),
    RelRes1,
    FundE1 (..),
    elimRelArr,
    elimRelBox,
    elimRelCoArr,
    elimRelCoArrR,
) where

import DHCore.Dep.Context
import DHCore.Dep.EraseThm (RStep (..), RTerm (..), substRTerm (..))
import DHCore.Dep.EraseThm.RuntimePSubst (lookupTailR (..), psubstR (..))
import DHCore.Dep.EraseThm.Step (CastOperand (..), representationalOperand)
import DHCore.Dep.Hilbert.SystemTCompileCore (rStepsAppL, rStepsCoApp, rStepsUnbox)
import DHCore.Dep.Lemmas (substShiftE (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit, SubList (..))
import DHCore.Dep.Logical.Open.Elim (tlamCastNoActive)
import DHCore.Dep.Logical.Open.EraseRel (RelArr (..), RelBox (..), RelCoArr (..), RelCoArrR (..), RelE0, RelE1, relCast, relExpandR, relExpandS)
import DHCore.Dep.Logical.Open.Relation (ArrValO (..), BoxValO (..), CoArrRValO (..), CoArrValO (..))
import DHCore.Dep.Logical.Open.Steps (OuterCast (..), ncsSingle, ncsTrans, preserveNcs, stepsAppL, stepsCoAppL, stepsCoAppRL, stepsTAppL)
import DHCore.Dep.Logical.Skeleton (SkelTy (..), skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEntryAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtShift, actEAtVarZero, actEntryAtShift)
import DHCore.Dep.Logical.Subst (SubOk (..), actEntryAtCons (..))
import DHCore.Dep.ScopedSelector.OpenReflect (OpenProgress (..), progressOpen)
import DHCore.Dep.Sig
import DHCore.Dep.Step (valueNoStep)
import DHCore.Dep.Subst (Hit)
import DHCore.Dep.Syntax hiding (RCoApp, shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [The binary fundamental lemma]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The binary fundamental lemma relates a logical term to its erasure under
related closing substitutions. It is the counterpart of the fundamental
lemma of graded (Abel, Danielsson and Eriksson, graded-type-theory, module
Graded.Erasure.LogicalRelation.Fundamental). It has the form of the open
fundamental theorem at the empty target (Note [The open fundamental
theorem] in "DHCore.Dep.Logical.Open.FundBase"), with 'RelE0' in place of
'Red0O'.

A 'RelSub' closes a context @g@ on both sides. The source side is a
'SubList' @sl@ at the empty target, as a 'SemSub' at the target @[]@:
each entry has its 'Hit' and its 'LogicalTypeHit', so 'relSubToSubOk'
gives the 'SubOk' of the substitution lemmas. The runtime side is a list
@rl@ of runtime terms, one for each entry, for 'psubstR'. 'RelPart'
relates the two replacements of one entry:

  * a term ('ETerm'): 'RelE1' at its type, because a Level 1 'ELet'
    binds a term at a Level 1 type;
  * a retained variable or a relevant type variable ('ERet', 'ETypeR'):
    'RelE0' at the skeleton of its type;
  * a type or coercion variable ('EType', 'ECoer', 'ECoerR'): the runtime
    replacement is 'RAbsurd', because 'RSUnbox' and 'RSCoBeta' substitute
    'RAbsurd' for these binders.

'RelPart' holds no kinding, because the closed relation has no worlds and
the lemma does not weaken. 'RPTerm' holds 'RelE1', as 'SPTerm' holds
'Red1O'. A binder at a Level 0 type ('LTyLam' and the default arm of
'LTyCaseLit') wraps its 'RelE0' in 'RE1Base' with the Level 0 runtime
type of the entry. 'LTyLet' binds the result of the bound term at its
level: 'fund0To1E' adds the runtime type at Level 0. 'LTyVar' at Level 0 projects
with 'relE1ToRelE0'. No logical term binds an 'ETypeR', so the lemma
never makes 'RPTypeR'. 'RPTypeR' follows 'SPTypeR'.

'RelRes' is the conclusion at one pair of substitutions: the source term
and its type under @sl@ at the target length 'Zero', and the runtime term
under @psubstR Zero rl@. 'FundE' quantifies 'RelRes' over all related
pairs. It binds @sl@ and @rl@ by @foreach@, because a binder case computes
with them ('psubstRCons'). Each case is a lemma at one pair: a premise
without a binder gives its 'RelRes', and a premise under a binder gives
its 'FundE'.

'elimRelArr', 'elimRelBox', 'elimRelCoArr' and 'elimRelCoArrR' are the
binary forms of 'elimRedArr' and the related functions in
"DHCore.Dep.Logical.Open.Elim". On the source side, a bare abstraction
takes the field directly. A cast abstraction pushes the cast
('SPushRApp' and the related rules), applies the field to the pushed
argument and casts the result ('relCast'). On the runtime side, the
function steps to its abstraction and takes one beta step ('RSBeta',
'RSUnbox' or 'RSCoBeta'). The runtime term has no casts, so both source
traces meet the same runtime trace.
-}

-- | The binary part of the replacement of one entry. See Note [The binary fundamental lemma].
type RelPart :: Sig -> RoleTable -> Expr -> RTerm -> Entry -> Type
data RelPart sig rt e0 r0 en where
    RPType :: RelPart sig rt e0 RAbsurd (EType k)
    RPTerm :: RelE1 sig rt a e0 r0 -> RelPart sig rt e0 r0 (ETerm a)
    RPRet :: RelE0 sig rt (skel0 sig rt a) e0 r0 -> RelPart sig rt e0 r0 (ERet a)
    RPTypeR :: RelE0 sig rt (skel0 sig rt a) e0 r0 -> RelPart sig rt e0 r0 (ETypeR a)
    RPCoer :: RelPart sig rt e0 RAbsurd (ECoer t1 t2)
    RPCoerR :: RelPart sig rt e0 RAbsurd (ECoerR t1 t2)

-- | Related closing substitutions of @g@. See Note [The binary fundamental lemma].
type RelSub :: Sig -> RoleTable -> List Entry -> SubList -> List RTerm -> Type
data RelSub sig rt g sl rl where
    RSubNil :: RelSub sig rt [] SLNil []
    RSubCons ::
        RelSub sig rt g rest rls ->
        Hit sig [] k0 e0 (actEntryAt Zero Zero rest en) ->
        LogicalTypeHit sig [] e0 (actEntryAt Zero Zero rest en) ->
        RelPart sig rt e0 r0 (actEntryAt Zero Zero rest en) ->
        RelSub sig rt (en : g) (SLCons k0 e0 rest) (r0 : rls)

-- | The source side of a 'RelSub'.
relSubToSubOk :: RelSub sig rt g sl rl -> SubOk sig [] sl g
relSubToSubOk RSubNil = SONil
relSubToSubOk (RSubCons rs hit lth _) = SOCons (relSubToSubOk rs) hit lth

-- | Look up a variable in a 'RelSub': the binary form of 'semSubVar'.
relSubVar ::
    foreach (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    RelSub sig rt g sl rl ->
    LookupEntry g x en ->
    RelPart sig rt (actEAt Zero Zero sl (EVar x)) (lookupTailR Zero rl x) (actEntryAt Zero Zero sl en)
relSubVar (en0 : _) (SLCons k0 e0 rest) Zero (RSubCons _ _ _ part) EHere =
    case actEAtVarZero Zero Zero rest of
        Refl -> case actEntryAtCons Zero Zero k0 e0 rest (shiftEntry Zero en0) of
            Refl -> case actEntryAtShift Zero Zero rest en0 of
                Refl -> case substShiftEntry Zero (cohEvidence k0 e0) (actEntryAt Zero Zero rest en0) of
                    Refl -> part
relSubVar (_ : g) (SLCons k0 e0 rest) (Succ x) (RSubCons rs _ _ _) (EThere l) =
    case entryAt g l of
        Is en' -> case actEAtShift Zero Zero rest (EVar x) of
            Refl -> case actEntryAtCons Zero Zero k0 e0 rest (shiftEntry Zero en') of
                Refl -> case substShiftE Zero (cohEvidence k0 e0) (actEAt Zero Zero rest (EVar x)) of
                    Refl -> case actEntryAtShift Zero Zero rest en' of
                        Refl -> case substShiftEntry Zero (cohEvidence k0 e0) (actEntryAt Zero Zero rest en') of
                            Refl -> relSubVar g rest x rs l

-- | The binary fundamental lemma at one pair of substitutions. See Note [The binary fundamental lemma].
type RelRes :: Sig -> RoleTable -> SubList -> List RTerm -> Expr -> Ty -> RTerm -> Type
type RelRes sig rt sl rl e a r = RelE0 sig rt (skel0 sig rt (actTyAt Zero Zero sl a)) (actEAt Zero Zero sl e) (psubstR Zero rl r)

-- | The binary fundamental lemma at each pair of related substitutions. See Note [The binary fundamental lemma].
type FundE :: Sig -> RoleTable -> List Entry -> Expr -> Ty -> RTerm -> Type
data FundE sig rt g e a r where
    FundE ::
        (foreach (sl :: SubList) (rl :: List RTerm) -> RelSub sig rt g sl rl -> RelRes sig rt sl rl e a r) ->
        FundE sig rt g e a r

{- | The binary fundamental lemma at Level 1 at one pair of substitutions.
See Note [The erasure relation at Level 1] in "DHCore.Dep.Logical.Open.EraseRel".
-}
type RelRes1 :: Sig -> RoleTable -> SubList -> List RTerm -> Expr -> Ty -> RTerm -> Type
type RelRes1 sig rt sl rl e a r = RelE1 sig rt (actTyAt Zero Zero sl a) (actEAt Zero Zero sl e) (psubstR Zero rl r)

-- | The binary fundamental lemma at Level 1 at each pair of related substitutions.
type FundE1 :: Sig -> RoleTable -> List Entry -> Expr -> Ty -> RTerm -> Type
data FundE1 sig rt g e a r where
    FundE1 ::
        (foreach (sl :: SubList) (rl :: List RTerm) -> RelSub sig rt g sl rl -> RelRes1 sig rt sl rl e a r) ->
        FundE1 sig rt g e a r

-- | Use the typing of the term under a representational cast.
underCastR :: HasType sig g (ECastR e rco) res -> (forall r. HasType sig g e r -> x) -> x
underCastR dc k = case representationalOperand dc of
    CastOperand d -> k d

-- | Eliminate 'RelArr' on an application. See Note [The binary fundamental lemma].
elimRelArr ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (sA :: SkelTy) (sB :: SkelTy) (f :: Expr) (u :: Expr) (ru :: RTerm) ->
    HasType sig [] (EApp f u) res ->
    RelE0 sig rt (SKArr sA sB) f rf ->
    RelE0 sig rt sA u ru ->
    RelE0 sig rt sB (EApp f u) (RApp rf ru)
elimRelArr sig rt ws sA sB f u ru dapp (RelArr av rst fn) relU =
    let rsteps = starTrans (rStepsAppL ru rst) (starSingle RSBeta)
     in case av of
            AVBareLam (Is tm) (Is mp) (Is a) (Is b) st ->
                relExpandS
                    sig
                    rt
                    sB
                    (stepsAppL st)
                    (relExpandR sig rt sB rsteps (fn (Is u) (Is ru) (preserveNcs sig [] ws (EApp f u) (EApp (ELam tm mp a b) u) dapp (stepsAppL st)) relU))
            AVBareLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) st ->
                relExpandS
                    sig
                    rt
                    sB
                    (stepsAppL st)
                    (relExpandR sig rt sB rsteps (fn (Is u) (Is ru) (preserveNcs sig [] ws (EApp f u) (EApp (ELamR tm vis mp a b) u) dapp (stepsAppL st)) relU))
            AVCastLam (Is tm) (Is mp) (Is a) (Is b) (Is r0) st ->
                underCastR
                    ( preserveNcs
                        sig
                        []
                        ws
                        (EApp f u)
                        (ECastR (EApp (ELam tm mp a b) (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u))
                        dapp
                        (ncsTrans (stepsAppL st) (ncsSingle Refl SPushRApp))
                    )
                    ( \dInner ->
                        relExpandS
                            sig
                            rt
                            sB
                            (ncsTrans (stepsAppL st) (ncsSingle Refl SPushRApp))
                            ( relExpandR
                                sig
                                rt
                                sB
                                rsteps
                                ( relCast
                                    sig
                                    rt
                                    sB
                                    (EApp (ELam tm mp a b) (ECastR u (RCoSym (RCoFunDom r0))))
                                    (OCRep (RCoFunInst r0 u))
                                    (fn (Is (ECastR u (RCoSym (RCoFunDom r0)))) (Is ru) dInner (relCast sig rt sA u (OCRep (RCoSym (RCoFunDom r0))) relU))
                                )
                            )
                    )
            AVCastLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) (Is r0) st ->
                underCastR
                    ( preserveNcs
                        sig
                        []
                        ws
                        (EApp f u)
                        (ECastR (EApp (ELamR tm vis mp a b) (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u))
                        dapp
                        (ncsTrans (stepsAppL st) (ncsSingle Refl SPushRAppR))
                    )
                    ( \dInner ->
                        relExpandS
                            sig
                            rt
                            sB
                            (ncsTrans (stepsAppL st) (ncsSingle Refl SPushRAppR))
                            ( relExpandR
                                sig
                                rt
                                sB
                                rsteps
                                ( relCast
                                    sig
                                    rt
                                    sB
                                    (EApp (ELamR tm vis mp a b) (ECastR u (RCoSym (RCoFunDom r0))))
                                    (OCRep (RCoFunInst r0 u))
                                    (fn (Is (ECastR u (RCoSym (RCoFunDom r0)))) (Is ru) dInner (relCast sig rt sA u (OCRep (RCoSym (RCoFunDom r0))) relU))
                                )
                            )
                    )

-- | Eliminate 'RelBox' on an index-type application. See Note [The binary fundamental lemma].
elimRelBox ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (sB :: SkelTy) (f :: Expr) (t :: Ty) ->
    HasType sig [] (ETApp f t) res ->
    RelE0 sig rt (SKBox sB) f rf ->
    RelE0 sig rt sB (ETApp f t) (RUnbox rf)
elimRelBox sig rt ws sB f t dtapp (RelBox bv rst fn) =
    let rsteps = starTrans (rStepsUnbox rst) (starSingle RSUnbox)
     in case bv of
            BVBare (Is tm) (Is a) (Is b) st ->
                relExpandS
                    sig
                    rt
                    sB
                    (stepsTAppL st)
                    (relExpandR sig rt sB rsteps (fn (Is t) (preserveNcs sig [] ws (ETApp f t) (ETApp (ETLam tm (KTy a) b) t) dtapp (stepsTAppL st))))
            BVCast (Is tm) (Is a) (Is b) (Is r0) st ->
                case progressOpen
                    sig
                    []
                    ws
                    NCNil
                    (ETApp (ECastR (ETLam tm (KTy a) b) r0) t)
                    (preserveNcs sig [] ws (ETApp f t) (ETApp (ECastR (ETLam tm (KTy a) b) r0) t) dtapp (stepsTAppL st)) of
                    OpenDone v -> case v of {}
                    OpenBlocked _ act -> tlamCastNoActive act
                    OpenNext _ stPush -> case stPush of
                        STAppL stBad -> valueNoStep (VCastR (CRVLam LVTLam)) stBad
                        SPushRTAppArr shk _ -> case shk of {}
                        SPushRTAppK _ ->
                            underCastR
                                ( preserveNcs
                                    sig
                                    []
                                    ws
                                    (ETApp f t)
                                    (ECastR (ETApp (ETLam tm (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) (RCoInstK r0 t))
                                    dtapp
                                    (ncsTrans (stepsTAppL st) (ncsSingle Refl stPush))
                                )
                                ( \dInner ->
                                    relExpandS
                                        sig
                                        rt
                                        sB
                                        (ncsTrans (stepsTAppL st) (ncsSingle Refl stPush))
                                        ( relExpandR
                                            sig
                                            rt
                                            sB
                                            rsteps
                                            ( relCast
                                                sig
                                                rt
                                                sB
                                                (ETApp (ETLam tm (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0))))))
                                                (OCRep (RCoInstK r0 t))
                                                (fn (Is (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) dInner)
                                            )
                                        )
                                )

-- | Eliminate 'RelCoArr' on a nominal coercion application. See Note [The binary fundamental lemma].
elimRelCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (sB :: SkelTy) (f :: Expr) (co :: Co) ->
    HasType sig [] (ECoApp f co) res ->
    RelE0 sig rt (SKCoArr sB) f rf ->
    RelE0 sig rt sB (ECoApp f co) (RCoApp rf)
elimRelCoArr sig rt ws sB f co dcoapp (RelCoArr cv rst fn) =
    let rsteps = starTrans (rStepsCoApp rst) (starSingle RSCoBeta)
     in case cv of
            CAVBare (Is t1) (Is t2) (Is b) st ->
                relExpandS
                    sig
                    rt
                    sB
                    (stepsCoAppL st)
                    (relExpandR sig rt sB rsteps (fn (Is co) (preserveNcs sig [] ws (ECoApp f co) (ECoApp (ECoLam t1 t2 b) co) dcoapp (stepsCoAppL st))))
            CAVCast (Is t1) (Is t2) (Is b) (Is r0) st ->
                underCastR
                    ( preserveNcs
                        sig
                        []
                        ws
                        (ECoApp f co)
                        (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) (RCoCoInst r0 co))
                        dcoapp
                        (ncsTrans (stepsCoAppL st) (ncsSingle Refl SPushRCoApp))
                    )
                    ( \dInner ->
                        relExpandS
                            sig
                            rt
                            sB
                            (ncsTrans (stepsCoAppL st) (ncsSingle Refl SPushRCoApp))
                            ( relExpandR
                                sig
                                rt
                                sB
                                rsteps
                                ( relCast
                                    sig
                                    rt
                                    sB
                                    (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0)))))
                                    (OCRep (RCoCoInst r0 co))
                                    (fn (Is (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) dInner)
                                )
                            )
                    )

-- | Eliminate 'RelCoArrR' on a representational coercion application. See Note [The binary fundamental lemma].
elimRelCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (sB :: SkelTy) (f :: Expr) (rco :: RCo) ->
    HasType sig [] (ECoAppR f rco) res ->
    RelE0 sig rt (SKCoArrR sB) f rf ->
    RelE0 sig rt sB (ECoAppR f rco) (RCoApp rf)
elimRelCoArrR sig rt ws sB f rco dcoapp (RelCoArrR cv rst fn) =
    let rsteps = starTrans (rStepsCoApp rst) (starSingle RSCoBeta)
     in case cv of
            CARBare (Is t1) (Is t2) (Is b) st ->
                relExpandS
                    sig
                    rt
                    sB
                    (stepsCoAppRL st)
                    (relExpandR sig rt sB rsteps (fn (Is rco) (preserveNcs sig [] ws (ECoAppR f rco) (ECoAppR (ECoLamR t1 t2 b) rco) dcoapp (stepsCoAppRL st))))
            CARCast (Is t1) (Is t2) (Is b) (Is r0) st ->
                underCastR
                    ( preserveNcs
                        sig
                        []
                        ws
                        (ECoAppR f rco)
                        (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) (RCoRCoInst r0 rco))
                        dcoapp
                        (ncsTrans (stepsCoAppRL st) (ncsSingle Refl SPushRCoAppR))
                    )
                    ( \dInner ->
                        relExpandS
                            sig
                            rt
                            sB
                            (ncsTrans (stepsCoAppRL st) (ncsSingle Refl SPushRCoAppR))
                            ( relExpandR
                                sig
                                rt
                                sB
                                rsteps
                                ( relCast
                                    sig
                                    rt
                                    sB
                                    (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0)))))
                                    (OCRep (RCoRCoInst r0 rco))
                                    (fn (Is (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) dInner)
                                )
                            )
                    )
