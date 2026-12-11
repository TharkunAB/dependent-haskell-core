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
    selectDataCaseAt,
    reduceDataCaseAt,
    reflectDataCaseAt,
    caseArgsLength,
    scrutineeLength,
    StructuralBody,
    UnfoldedDataFixAt,
    unfoldDataFixAt,
    betaScrutineeAt,
    appSLNil,
    shiftLamArgs,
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
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.Neutral (Ne (NeCase), NeReach (..), NeVal (NVBase))
import DHCore.Dep.Logical.Open.Elim (reflect0)
import DHCore.Dep.Logical.Open.FixNatN (actEAtPos)
import DHCore.Dep.Logical.Open.Relation (Red0O)
import DHCore.Dep.Logical.Open.Steps (ncsTrans, stepsCaseScrut)
import DHCore.Dep.Logical.Skeleton (SkelTy)
import DHCore.Dep.Logical.SubAction (actEAt (..), actEsAt (..), actTyAt (..), lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtLam, actEsAtCons)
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

-- | Locate an ordinary alternative under the fixed point and argument binders.
selectFixBranchAt ::
    foreach (sl :: SubList) (t :: Nat) (alts :: List DataFixAlt) ->
    Lookup alts j (MkDataFixAlt bs ps e) ->
    Lookup
        (actEsAt Zero Zero sl (dataFixAlts t alts))
        j
        (actEAt Zero Zero sl (lamsE (shiftLamBs (Succ t) bs) (applyDirectCalls Zero (lamsLen (Succ t) bs) ps e)))
selectFixBranchAt _ _ [] l = case l of {}
selectFixBranchAt sl t (MkDataFixAlt bs ps e : as) l =
    case actEsAtCons Zero Zero sl (lamsE (shiftLamBs (Succ t) bs) (applyDirectCalls Zero (lamsLen (Succ t) bs) ps e)) (dataFixAlts t as) of
        Refl -> case l of
            LHere -> LHere
            LThere at -> LThere (selectFixBranchAt sl t as at)

-- | Binding the scrutinee adds one entry after the trailing arguments.
scrutineeLength :: foreach (ys :: SubList) (w :: Expr) -> lenSL (appSL ys (bindArg w SLNil)) :~: Succ (lenSL ys)
scrutineeLength SLNil _ = Refl
scrutineeLength (SLCons _ _ ys) w = case scrutineeLength ys w of Refl -> Refl

-- | Moving the suffix after the scrutinee preserves the substitution.
appendScrutinee ::
    foreach (ys :: SubList) (w :: Expr) (f :: Expr) ->
    appSL ys (bindArg w (bindArg f SLNil)) :~: appSL (appSL ys (bindArg w SLNil)) (bindArg f SLNil)
appendScrutinee SLNil _ _ = Refl
appendScrutinee (SLCons _ _ ys) w f = case appendScrutinee ys w f of Refl -> Refl

-- | Select the fully applied alternative and expose its field applications.
selectDataCaseAt ::
    foreach (ys :: SubList) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (bs :: List LamB) (ps :: List Nat) (e :: Expr) ->
    foreach (w :: Expr) (f :: Expr) (es :: List Expr) ->
    Lookup alts j (MkDataFixAlt bs ps e) ->
    StepsTo sig g w (ECon d j ts (ordinaryTags es) [] [] es) ->
    FieldsReady ELit (ordinaryTags es) es ->
    NonCastSteps
        sig
        g
        (actEAt Zero Zero (appSL ys (bindArg w (bindArg f SLNil))) (ECase q (EVar (lenSL ys)) r (dataFixAlts (lenSL ys) alts)))
        (applyArgs (actEAt Zero Zero (appSL ys (bindArg w (bindArg f SLNil))) (lamsE (shiftLamBs (Succ (lenSL ys)) bs) (applyDirectCalls Zero (lamsLen (Succ (lenSL ys)) bs) ps e))) es)
selectDataCaseAt ys q r alts bs ps e w f es at st ready =
    let sl = appSL ys (bindArg w (bindArg f SLNil))
        t = lenSL ys
        branch = lamsE (shiftLamBs (Succ t) bs) (applyDirectCalls Zero (lamsLen (Succ t) bs) ps e)
     in case actEAtCase Zero Zero sl q (EVar t) r (dataFixAlts t alts) of
            Refl -> case actEAtPos Zero ys (RANom (CoRefl unitBody)) w (bindArg f SLNil) of
                Refl -> selectStructuralHead (actEAt Zero Zero sl branch) es st ready (selectFixBranchAt sl t alts at)

-- | Return the selected branch after binding its fields and recursive results.
reduceDataCaseAt ::
    foreach (ys :: SubList) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (bs :: List LamB) (ps :: List Nat) (e :: Expr) ->
    foreach (w :: Expr) (f :: Expr) (es :: List Expr) (recs :: List Expr) ->
    Lookup alts j (MkDataFixAlt bs ps e) ->
    StepsTo sig g w (ECon d j ts (ordinaryTags es) [] [] es) ->
    FieldsReady ELit (ordinaryTags es) es ->
    LamArgs bs es ->
    BoundFields (bindArgs es (appSL ys (bindArg w SLNil))) ps recs ->
    NonCastSteps
        sig
        g
        (actEAt Zero Zero (appSL ys (bindArg w (bindArg f SLNil))) (ECase q (EVar (lenSL ys)) r (dataFixAlts (lenSL ys) alts)))
        (actEAt Zero Zero (recursiveArgs recs f (appSL (bindArgs es (appSL ys (bindArg w SLNil))) SLNil)) e)
reduceDataCaseAt ys q r alts bs ps e w f es recs at step ready args bound =
    let sl = appSL ys (bindArg w (bindArg f SLNil))
        prefix = appSL ys (bindArg w SLNil)
        fsl = bindArg f SLNil
        t = lenSL ys
        body = applyDirectCalls Zero (lamsLen (Succ t) bs) ps e
     in case appendScrutinee ys w f of
            Refl -> case bindArgsAppend es prefix fsl of
                Refl -> case lenBindArgs prefix bs es args of
                    Refl -> case scrutineeLength ys w of
                        Refl -> case unfoldDirectCalls Zero Zero (bindArgs es prefix) (RANom (CoRefl unitBody)) f SLNil ps recs e bound of
                            Refl ->
                                ncsTrans
                                    (selectDataCaseAt ys q r alts bs ps e w f es at step ready)
                                    (betaFields Zero sl (shiftLamBs (Succ t) bs) body es (shiftLamArgs (Succ t) bs args))

-- | The list binds the trailing arguments, scrutinee and fixed point.
caseArgsLength :: foreach (ys :: SubList) (w :: Expr) (f :: Expr) -> lenSL (appSL ys (bindArg w (bindArg f SLNil))) :~: Succ (Succ (lenSL ys))
caseArgsLength SLNil _ _ = Refl
caseArgsLength (SLCons _ _ ys) w f = case caseArgsLength ys w f of Refl -> Refl

-- | Appending an empty list leaves the substitution alone.
appSLNil :: foreach (pre :: SubList) -> appSL pre SLNil :~: pre
appSLNil SLNil = Refl
appSLNil (SLCons _ _ pre) = case appSLNil pre of Refl -> Refl

-- | An open scrutinee remains neutral after the case is exposed.
reflectDataCaseAt ::
    foreach (sig :: Sig) (rt :: RoleTable) (sk :: SkelTy) (ys :: SubList) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (w :: Expr) (f :: Expr) ->
    NeReach sig g w ->
    Red0O
        sig
        rt
        sk
        g
        ( actEAt
            Zero
            Zero
            (appSL ys (bindArg w (bindArg f SLNil)))
            (ECase q (EVar (lenSL ys)) r (dataFixAlts (lenSL ys) alts))
        )
reflectDataCaseAt sig rt sk ys q r alts w f neutral =
    let sl = appSL ys (bindArg w (bindArg f SLNil))
        depth = lenSL ys
        branches = dataFixAlts depth alts
     in case actEAtCase Zero Zero sl q (EVar depth) r branches of
            Refl -> case actEAtPos Zero ys (RANom (CoRefl unitBody)) w (bindArg f SLNil) of
                Refl -> reflectStructuralCase sig rt sk (actTyAt Zero Zero sl q) (actTyAt Zero Zero sl r) (actEsAt Zero Zero sl branches) neutral

-- | The body of a structural fixed point under the scrutinee and self.
type StructuralBody bs q r alts =
    lamsE
        (shiftLamBs (Succ Zero) bs)
        (ECase q (EVar (lamsLen Zero bs)) r (dataFixAlts (lamsLen Zero bs) alts))

-- | The initial lambda after unfolding a fixed point.
type UnfoldedDataFixAt f tm mp d bs q r alts =
    ELam
        tm
        (substTy Zero (termRepl f) mp)
        (substTy Zero (termRepl f) d)
        (substE (Succ Zero) (shiftRepl Zero (termRepl f)) (StructuralBody bs q r alts))

-- | Unfold a structural fixed point without moving its cases under lambdas.
unfoldDataFixAt ::
    forall sig g.
    foreach (a :: Ty) (d :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    Step sig g (dataFix a d tm mp bs q r alts) (UnfoldedDataFixAt (dataFix a d tm mp bs q r alts) tm mp d bs q r alts)
unfoldDataFixAt _ _ _ _ _ _ _ _ = SFix

-- | Substitute the first argument under the remaining lambdas.
betaScrutineeAt ::
    foreach (f :: Expr) (d :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (w :: Expr) ->
    NonCastSteps
        sig
        g
        (EApp (UnfoldedDataFixAt f tm mp d bs q r alts) w)
        (actEAt Zero Zero (bindArg w (bindArg f SLNil)) (StructuralBody bs q r alts))
betaScrutineeAt f _ _ _ _ _ _ _ _ =
    case shiftReflect Zero f of
        Refl -> NCSStep Refl SBeta NCSRefl
