{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Unfolding and reduction of an ordinary structural case.
module DHCore.Dep.Logical.FixDataSteps (
    LamArgs (..),
    bindArg (..),
    bindArgs (..),
    bindArgsCons,
    bindArgsNil,
    ordinaryTags (..),
    argsSteps,
    selectStructuralHead,
    reflectStructuralCase,
    simpleDataCase,
    selectFixBranch,
    shiftLamArgs,
    UnfoldedDataFix,
    unaryFixStep,
    unaryBeta,
    bindArgsAppend,
    lenBindArgs,
    betaField,
) where

import DHCore.Dep.Ends (applyOrd (..))
import DHCore.Dep.Logical.FixDataAct (BoundFields, recursiveArgs (..))
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), applyDirectCalls (..), dataFix (..), dataFixAlts (..))
import DHCore.Dep.Logical.FixDataUnfold (unfoldDirectCalls)
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsE (..), lamsLen (..), shiftLamBs (..))
import DHCore.Dep.Logical.NbE (DummyK, SubList (..))
import DHCore.Dep.Logical.Neutral (Ne (NeCase), NeReach (..), NeVal (NVBase))
import DHCore.Dep.Logical.Open.Elim (reflect0)
import DHCore.Dep.Logical.Open.Relation (Red0O)
import DHCore.Dep.Logical.Open.Steps (ncsTrans, stepsCaseScrut)
import DHCore.Dep.Logical.Skeleton (SkelTy)
import DHCore.Dep.Logical.SubAction (actEAt (..), actEsAt (..), actTyAt (..), lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtLam, actEAtVarZero, actEsAtCons)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Sig (Lookup (..), RoleTable, Sig)
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (NonCastSteps (..), Step (..), StepsTo)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Extend the substitution with an ordinary term.
bindArg :: Expr -> SubList -> SubList
bindArg e sl = SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e sl

-- | Bind the constructor arguments from left to right.
bindArgs :: List Expr -> SubList -> SubList
bindArgs [] sl = sl
bindArgs (e : es) sl = bindArgs es (bindArg e sl)

-- | Binding no arguments keeps the current substitution.
bindArgsNil :: foreach (sl :: SubList) -> bindArgs [] sl :~: sl
bindArgsNil _ = Refl

-- | Binding a new argument extends the substitution before binding its tail.
bindArgsCons :: foreach (e :: Expr) (es :: List Expr) (sl :: SubList) -> bindArgs (e : es) sl :~: bindArgs es (bindArg e sl)
bindArgsCons _ _ _ = Refl

-- | One value per lambda in the telescope.
type LamArgs :: List LamB -> List Expr -> Type
data LamArgs bs es where
    NoArgs :: LamArgs [] []
    OneArg :: LamArgs bs es -> LamArgs (b : bs) (e : es)

-- | Binding arguments adds its entries before an appended ambient substitution.
bindArgsAppend ::
    foreach (es :: List Expr) (before :: SubList) (rest :: SubList) ->
    bindArgs es (appSL before rest) :~: appSL (bindArgs es before) rest
bindArgsAppend [] _ _ = Refl
bindArgsAppend (e : es) before rest =
    bindArgsAppend es (bindArg e before) rest

-- | The slot tags of ordinary value arguments.
ordinaryTags :: List Expr -> List SlotTag
ordinaryTags [] = []
ordinaryTags (_ : es) = TagTm : ordinaryTags es

-- | Applying ordinary constructor arguments is a left-associated application.
ordinaryApply ::
    foreach (es :: List Expr) (f :: Expr) ->
    applyOrd (ordinaryTags es) f [] [] es :~: applyArgs f es
ordinaryApply [] _ = Refl
ordinaryApply (e : es) f = ordinaryApply es (EApp f e)

-- | Lift a trace into the function position of one application.
appSteps :: foreach (e :: Expr) -> NonCastSteps sig g f f' -> NonCastSteps sig g (EApp f e) (EApp f' e)
appSteps _ NCSRefl = NCSRefl
appSteps e (NCSStep _ step rest) = NCSStep Refl (SAppL step) (appSteps e rest)

-- | Lift a trace into the function position of all trailing applications.
argsSteps ::
    foreach (es :: List Expr) ->
    NonCastSteps sig g f f' ->
    NonCastSteps sig g (applyArgs f es) (applyArgs f' es)
argsSteps [] st = st
argsSteps (e : es) st = argsSteps es (appSteps e st)

-- | Discharge the first term lambda with one field.
betaField ::
    foreach (n :: Nat) (sl :: SubList) (tm :: TermMode) (mp :: Ty) (a :: Ty) (b :: Expr) (e :: Expr) ->
    NonCastSteps
        sig
        g
        (EApp (ELam tm (actTyAt n Zero sl mp) (actTyAt n Zero sl a) (actEAt n (Succ Zero) sl b)) e)
        (actEAt n Zero (bindArg e sl) b)
betaField _ _ _ _ _ _ _ = NCSStep Refl SBeta NCSRefl

-- | Applying closed or open fields discharges the lambdas of an alternative.
betaFields ::
    forall sig g.
    foreach (n :: Nat) (sl :: SubList) (bs :: List LamB) (e :: Expr) (es :: List Expr) ->
    LamArgs bs es ->
    NonCastSteps
        sig
        g
        (applyArgs (actEAt n Zero sl (lamsE bs e)) es)
        (actEAt n Zero (bindArgs es sl) e)
betaFields _ _ [] _ [] NoArgs = NCSRefl
betaFields n sl (MkLamB tm mp a : bs) e (v : es) (OneArg rest) =
    case actEAtLam n Zero sl tm mp a (lamsE bs e) of
        Refl ->
            ncsTrans
                (argsSteps es (betaField n sl tm mp a (lamsE bs e) v))
                (betaFields n (bindArg v sl) bs e es rest)

-- | Take the case step after demanding the constructor.
selectStructuralHead ::
    foreach (e :: Expr) (es :: List Expr) ->
    StepsTo sig g scrut (ECon d j ts (ordinaryTags es) [] [] es) ->
    FieldsReady ELit (ordinaryTags es) es ->
    Lookup alts j e ->
    NonCastSteps sig g (ECase q scrut r alts) (applyArgs e es)
selectStructuralHead e es st ready at =
    case ordinaryApply es e of
        Refl -> ncsTrans (stepsCaseScrut st) (NCSStep Refl (SCase ready at) NCSRefl)

-- | Select one alternative and substitute the values of its ordinary fields.
selectStructuralAlt ::
    foreach (n :: Nat) (sl :: SubList) (bs :: List LamB) (e :: Expr) (es :: List Expr) ->
    StepsTo sig g scrut (ECon d j ts (ordinaryTags es) [] [] es) ->
    FieldsReady ELit (ordinaryTags es) es ->
    Lookup alts j (actEAt n Zero sl (lamsE bs e)) ->
    LamArgs bs es ->
    NonCastSteps
        sig
        g
        (ECase q scrut r alts)
        (actEAt n Zero (bindArgs es sl) e)
selectStructuralAlt n sl bs e es st ready at args =
    ncsTrans
        (selectStructuralHead (actEAt n Zero sl (lamsE bs e)) es st ready at)
        (betaFields n sl bs e es args)

-- | An ordinary structural case is neutral when its scrutinee is neutral.
reflectStructuralCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (result :: SkelTy) (q :: Ty) (r :: Ty) (alts :: List Expr) ->
    NeReach sig g scrut ->
    Red0O sig rt result g (ECase q scrut r alts)
reflectStructuralCase sig rt result q r alts (NeReach n st ne) =
    reflect0 sig rt result (NVBase (ECase q n r alts) (NeCase ne) (stepsCaseScrut st))

-- | Inserting an outer binder preserves the number of fields.
shiftLamArgs ::
    foreach (n :: Nat) (bs :: List LamB) ->
    LamArgs bs es ->
    LamArgs (shiftLamBs n bs) es
shiftLamArgs _ [] NoArgs = NoArgs
shiftLamArgs n (MkLamB _ _ _ : bs) (OneArg rest) =
    OneArg (shiftLamArgs (Succ n) bs rest)

-- | Binding the fields adds one substitution entry for each lambda.
lenBindArgs ::
    foreach (sl :: SubList) (bs :: List LamB) (es :: List Expr) ->
    LamArgs bs es ->
    lenSL (bindArgs es sl) :~: lamsLen (lenSL sl) bs
lenBindArgs _ [] [] NoArgs = Refl
lenBindArgs sl (_ : bs) (e : es) (OneArg rest) =
    lenBindArgs (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e sl) bs es rest

-- | Scope the selected structural branch under the fixed point and scrutinee.
selectFixBranch ::
    foreach (sl :: SubList) (alts :: List DataFixAlt) ->
    Lookup alts j (MkDataFixAlt bs ps e) ->
    Lookup
        (actEsAt Zero Zero sl (dataFixAlts Zero alts))
        j
        (actEAt Zero Zero sl (lamsE (shiftLamBs (Succ Zero) bs) (applyDirectCalls Zero (lamsLen (Succ Zero) bs) ps e)))
selectFixBranch _ [] l = case l of {}
selectFixBranch sl (MkDataFixAlt bs ps e : as) l =
    case actEsAtCons Zero Zero sl (lamsE (shiftLamBs (Succ Zero) bs) (applyDirectCalls Zero (lamsLen (Succ Zero) bs) ps e)) (dataFixAlts Zero as) of
        Refl -> case l of
            LHere -> LHere
            LThere at -> LThere (selectFixBranch sl as at)

{- | The case with the scrutinee and fixed point already bound reaches the
branch premise with the observed fields and its direct recursive calls.
-}
simpleDataCase ::
    foreach (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (bs :: List LamB) (ps :: List Nat) (e :: Expr) ->
    foreach (w :: Expr) (f :: Expr) (es :: List Expr) (recs :: List Expr) ->
    Lookup alts j (MkDataFixAlt bs ps e) ->
    LamArgs bs es ->
    BoundFields (bindArgs es (SLCons DummyK w SLNil)) ps recs ->
    StepsTo sig g w (ECon d j ts (ordinaryTags es) [] [] es) ->
    FieldsReady ELit (ordinaryTags es) es ->
    NonCastSteps
        sig
        g
        (actEAt Zero Zero (SLCons DummyK w (SLCons DummyK f SLNil)) (ECase q (EVar Zero) r (dataFixAlts Zero alts)))
        (actEAt Zero Zero (recursiveArgs recs f (appSL (bindArgs es (SLCons DummyK w SLNil)) SLNil)) e)
simpleDataCase q r alts bs ps e w f es recs at args bound st ready =
    let wsl = SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w SLNil
        fsl = SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f SLNil
        sl = SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w fsl
     in case actEAtCase Zero Zero sl q (EVar Zero) r (dataFixAlts Zero alts) of
            Refl -> case actEAtVarZero Zero Zero fsl of
                Refl -> case bindArgsAppend es wsl fsl of
                    Refl -> case lenBindArgs wsl bs es args of
                        Refl -> case unfoldDirectCalls Zero Zero (bindArgs es wsl) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f SLNil ps recs e bound of
                            Refl ->
                                selectStructuralAlt
                                    Zero
                                    sl
                                    (shiftLamBs (Succ Zero) bs)
                                    (applyDirectCalls Zero (lamsLen (Succ Zero) bs) ps e)
                                    es
                                    st
                                    ready
                                    (selectFixBranch sl alts at)
                                    (shiftLamArgs (Succ Zero) bs args)

-- | The lambda after unfolding the fixed point, with its argument still bound.
type UnfoldedDataFix f tm mp d q r alts =
    ELam
        tm
        (substTy Zero (termRepl f) mp)
        (substTy Zero (termRepl f) d)
        (substE (Succ Zero) (shiftRepl Zero (termRepl f)) (ECase q (EVar Zero) r (dataFixAlts Zero alts)))

-- | Unfold a structural fixed point with no lambdas after the scrutinee.
unaryFixStep ::
    forall sig g.
    foreach (a :: Ty) (d :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    Step sig g (dataFix a d tm mp [] q r alts) (UnfoldedDataFix (dataFix a d tm mp [] q r alts) tm mp d q r alts)
unaryFixStep _ _ _ _ _ _ _ = SFix

-- | Apply the unfolded lambda and bind the scrutinee and fixed point.
unaryBeta ::
    foreach (f :: Expr) (d :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (w :: Expr) ->
    NonCastSteps
        sig
        g
        (EApp (UnfoldedDataFix f tm mp d q r alts) w)
        (actEAt Zero Zero (SLCons DummyK w (SLCons DummyK f SLNil)) (ECase q (EVar Zero) r (dataFixAlts Zero alts)))
unaryBeta f _ _ _ _ _ _ _ =
    case shiftReflect Zero f of
        Refl -> NCSStep Refl SBeta NCSRefl
