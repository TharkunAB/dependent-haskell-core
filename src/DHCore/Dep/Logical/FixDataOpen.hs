{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Unfold a structural fixed point and evaluate its case after all trailing arguments.
module DHCore.Dep.Logical.FixDataOpen (OpenCallAt (..), OpenBuildLeaf, OpenTrailUnfold, activeFixNotCast, buildCurriedTrailO, neutralTrailLeaf, openCaseAfterArguments, pairedOpenTrail, unfoldTrailO, wkActTys) where

import DHCore.Arith (leRefl, leSuccR, leToLtSucc, plusSucc, plusZero)
import DHCore.Dep.Logical.FixDataAct (FixAltScope, actFixAlts, actStructuralAlts (..))
import DHCore.Dep.Logical.FixDataApplication (OpenCall (..))
import DHCore.Dep.Logical.FixDataBranch (ActiveCase)
import DHCore.Dep.Logical.FixDataFuture (BuildTrailCall, OpenNeutralView (..))
import DHCore.Dep.Logical.FixDataPremise (actEAtAppend)
import DHCore.Dep.Logical.FixDataSteps (StructuralBody, argsSteps, bindArg (..), bindArgs (..), bindArgsAppend, lenBindArgs, reflectDataCaseAt)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, dataFix (..), dataFixAlts (..))
import DHCore.Dep.Logical.FixDataTrail (PairedTrail (..), TypedTrail (..))
import DHCore.Dep.Logical.FixDataTrailOpen (TrailArgsO, TrailValuesO (..), trailLambdaO, trailTelO, trailTypingO, trailValuesO, wkTrailSub)
import DHCore.Dep.Logical.FixNat (appSL (..), arrsTy (..), lamsLenShift, skArrs (..))
import DHCore.Dep.Logical.FixNatAct (actEAtFix, actEAtVarLt)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsE (..), lamsLen (..), shiftLamBs (..), telLift (..))
import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..))
import DHCore.Dep.Logical.Open.FixNatFund (skelsAct (..))
import DHCore.Dep.Logical.Open.FixNatN (wkRArgAtK, wkSLApp)
import DHCore.Dep.Logical.Open.FundBase (worldHere)
import DHCore.Dep.Logical.Open.Relation (Red0O, World (..), red0Expand, worldTarget, worldWk)
import DHCore.Dep.Logical.Open.SemSub (SemSub, semSubToSubOk, semSubWk, wkActE, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Open.Steps (preserveNcs)
import DHCore.Dep.Logical.Skeleton (SkelTy)
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), actTysAt (..), lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtLam, actTyAtArr, actTysAtCons, actTysAtNil)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Wk (Wk, compWk (..), wkEAt (..), wkTyAt (..), wkTysAt (..))
import DHCore.Dep.Logical.WkCommute (wkTysAtCons, wkTysAtNil)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Sig (Is (..), RoleTable, Sig)
import DHCore.Dep.Step (stepTarget)
import DHCore.Dep.Syntax (Expr (..), TermMode, Ty (TArr), shiftRepl (..), substE (..), substTy (..), termRepl (..))
import DHCore.Dep.Typing (Entry, HasType (..), NonCastSteps (..), RolesSig, Step (..), WfSig, isCast (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Moving the ambient suffix below the case bindings keeps the same list.
splitCasePrefix ::
    foreach (ys :: SubList) (w :: Expr) (f :: Expr) (ambient :: SubList) ->
    appSL ys (bindArg w (bindArg f ambient)) :~: appSL (appSL ys (bindArg w (bindArg f SLNil))) ambient
splitCasePrefix SLNil _ _ _ = Refl
splitCasePrefix (SLCons _ _ ys) w f ambient = case splitCasePrefix ys w f ambient of Refl -> Refl

-- | The case binds the trailing arguments, the scrutinee and the original function.
casePrefixLength ::
    foreach (ys :: SubList) (w :: Expr) (f :: Expr) ->
    lenSL (appSL ys (bindArg w (bindArg f SLNil))) :~: Succ (Succ (lenSL ys))
casePrefixLength SLNil _ _ = Refl
casePrefixLength (SLCons _ _ ys) w f = case casePrefixLength ys w f of Refl -> Refl

-- | Ambient substitutions act below the entire active case.
splitDataCaseAt ::
    foreach (n :: Nat) (ys :: SubList) (w :: Expr) (f :: Expr) (ambient :: SubList) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    FixAltScope (lenSL ys) alts ->
    actEAt n Zero (appSL ys (bindArg w (bindArg f ambient))) (ECase q (EVar (lenSL ys)) r (dataFixAlts (lenSL ys) alts))
        :~: actEAt
                Zero
                Zero
                (appSL ys (bindArg w (bindArg f SLNil)))
                ( ECase
                    (actTyAt n (Succ (Succ (lenSL ys))) ambient q)
                    (EVar (lenSL ys))
                    (actTyAt n (Succ (Succ (lenSL ys))) ambient r)
                    (dataFixAlts (lenSL ys) (actStructuralAlts n (Succ (lenSL ys)) ambient alts))
                )
splitDataCaseAt n ys w f ambient q r alts scope =
    let t = lenSL ys
        c = Succ (Succ t)
        pre = appSL ys (bindArg w (bindArg f SLNil))
        body = ECase q (EVar t) r (dataFixAlts t alts)
     in case splitCasePrefix ys w f ambient of
            Refl -> case actEAtAppend n Zero pre ambient body of
                Refl -> case casePrefixLength ys w f of
                    Refl -> case actEAtCase n c ambient q (EVar t) r (dataFixAlts t alts) of
                        Refl -> case actEAtVarLt n c ambient t (leToLtSucc (leSuccR (leRefl t))) of
                            Refl -> case actFixAlts n (Succ t) t ambient alts (leRefl (Succ t)) scope of
                                Refl -> Refl

-- | The argument skeletons have the same number of entries as the telescope.
pairedOpenTrail :: foreach (sig :: Sig) (rt :: RoleTable) (n :: Nat) (sl :: SubList) (k :: Nat) (bs :: List LamB) -> PairedTrail (shiftLamBs k (telLift k bs)) (skelsAct sig rt n sl bs)
pairedOpenTrail _ _ _ _ _ [] = TrailEnd
pairedOpenTrail sig rt n sl k (MkLamB _ _ _ : bs) = TrailNext (pairedOpenTrail sig rt n sl (Succ k) bs)

-- | The datatype's arguments are instantiated alike in both world representations.
wkActTys ::
    foreach (g :: List Entry) (sl :: SubList) (ts :: List Ty) ->
    World sig w gt g ->
    wkTysAt w Zero (actTysAt (lenEntries g) Zero sl ts) :~: actTysAt (lenEntries gt) Zero (wkSL w sl) ts
wkActTys g sl ts wd = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case worldTarget g wd of
            Is gt -> case ts of
                [] -> case actTysAtNil (lenEntries g) Zero sl of
                    Refl -> case wkTysAtNil @Zero w of
                        Refl -> case actTysAtNil (lenEntries gt) Zero (wkSL w sl) of Refl -> Refl
                t : rest -> case actTysAtCons (lenEntries g) Zero sl t rest of
                    Refl -> case wkTysAtCons @Zero @(actTyAt (lenEntries g) Zero sl t) @(actTysAt (lenEntries g) Zero sl rest) w of
                        Refl -> case actTysAtCons (lenEntries gt) Zero (wkSL w sl) t rest of
                            Refl -> case wkActTy g Zero sl t we of
                                Refl -> case wkActTys g sl rest wd of Refl -> Refl

-- | An ordinary argument list weakens the old scrutinee and recursive binder.
wkTrailCaseArgs ::
    foreach (first :: List Entry) (ambient :: SubList) (origin :: Expr) (w1 :: Wk) (v :: Expr) ->
    World sig w2 gt first ->
    wkSL w2 (bindArg v (bindArg (actEAt (lenEntries first) Zero (wkSL w1 ambient) origin) (wkSL w1 ambient)))
        :~: bindArg
                (wkEAt w2 Zero v)
                (bindArg (actEAt (lenEntries gt) Zero (wkSL (compWk w2 w1) ambient) origin) (wkSL (compWk w2 w1) ambient))
wkTrailCaseArgs first ambient origin w1 _ wd = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w2 -> case wkRArgAtK w2 Zero of
            Refl -> case wkActE first Zero (wkSL w1 ambient) origin we of
                Refl -> case wkTrailSub w2 w1 ambient of Refl -> Refl

-- | Express all runtime bindings in the final world.
rerootTrailArgs ::
    foreach (first :: List Entry) (ambient :: SubList) (origin :: Expr) (w1 :: Wk) (v :: Expr) (es :: List Expr) ->
    World sig w2 gt first ->
    bindArgs es (wkSL w2 (bindArg v (bindArg (actEAt (lenEntries first) Zero (wkSL w1 ambient) origin) (wkSL w1 ambient))))
        :~: appSL
                (bindArgs es SLNil)
                ( bindArg
                    (wkEAt w2 Zero v)
                    (bindArg (actEAt (lenEntries gt) Zero (wkSL (compWk w2 w1) ambient) origin) (wkSL (compWk w2 w1) ambient))
                )
rerootTrailArgs first ambient origin w1 v es wd =
    case worldWk wd of
        Is w2 -> case worldTarget first wd of
            Is gt -> case wkTrailCaseArgs first ambient origin w1 v wd of
                Refl ->
                    bindArgsAppend
                        es
                        SLNil
                        ( bindArg
                            (wkEAt w2 Zero v)
                            (bindArg (actEAt (lenEntries gt) Zero (wkSL (compWk w2 w1) ambient) origin) (wkSL (compWk w2 w1) ambient))
                        )

-- | The typed case reached after all applications has the ordinary active form.
openCaseAfterArguments ::
    foreach (n :: Nat) (final :: SubList) (ys :: SubList) (v :: Expr) (f :: Expr) (ambient :: SubList) (width :: Nat) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    final :~: appSL ys (bindArg v (bindArg f ambient)) ->
    lenSL ys :~: width ->
    FixAltScope width alts ->
    actEAt n Zero final (ECase q (EVar width) r (dataFixAlts width alts))
        :~: ActiveCase ys v f (actTyAt n (Succ (Succ (lenSL ys))) ambient q) (actTyAt n (Succ (Succ (lenSL ys))) ambient r) (actStructuralAlts n (Succ (lenSL ys)) ambient alts)
openCaseAfterArguments n _ ys v f ambient _ q r alts Refl Refl scope = splitDataCaseAt n ys v f ambient q r alts scope

-- | The logical leaf under the arguments and its typing in their final world.
type TypedTrailLeafO sig rt g sl bs sks skB branch =
    forall t.
    foreach (target :: List Entry) (final :: SubList) ->
    TrailArgsO sig rt g sl bs sks target final ->
    HasType sig target (actEAt (lenEntries target) Zero final branch) t ->
    Red0O sig rt skB target (actEAt (lenEntries target) Zero final branch)

-- | The case becomes reducible after the caller supplies the remaining arguments.
trailCallO ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (f :: Expr) (lam :: Expr) (w :: Expr) (sl :: SubList) (bs :: List LamB) (branch :: Expr) ->
    foreach (sks :: List SkelTy) (skB :: SkelTy) ->
    WfSig sig ->
    PairedTrail bs sks ->
    NonCastSteps sig g f lam ->
    NonCastSteps sig g (EApp lam w) (actEAt (lenEntries g) Zero sl (lamsE bs branch)) ->
    HasType sig g (EApp lam w) t ->
    TypedTrailLeafO sig rt g sl bs sks skB branch ->
    OpenCall sig rt (skArrs sks skB) g f lam w
trailCallO sig rt g _ lam w sl bs branch sks skB ws paired unfold beta dApp leaf =
    let body = actEAt (lenEntries g) Zero sl (lamsE bs branch)
        sk = skArrs sks skB
        dl = preserveNcs sig g ws (EApp lam w) body dApp beta
        tel =
            trailTelO
                sig
                rt
                g
                sl
                bs
                sks
                skB
                branch
                paired
                ( \target final args -> case trailTypingO sig g sl bs branch ws dl args of
                    TypedTrail dt -> leaf target final args dt
                )
        red = trailLambdaO sig rt g sl bs sks skB branch tel
        out = red0Expand sig rt sk beta red
     in OpenCall (red0Expand sig rt sk (argsSteps [w] unfold) out) out

-- | The body of a fixed-point unfolding, instantiated at its current world.
type OpenTrailBody f g ambient body =
    substE (Succ Zero) (shiftRepl Zero (termRepl f)) (actEAt (lenEntries g) (Succ (Succ Zero)) ambient body)

-- | Unfolding keeps the scrutinee and trailing binders in their original order.
type OpenTrailUnfold f g ambient tm mp d body =
    ELam
        tm
        (substTy Zero (termRepl f) (actTyAt (lenEntries g) (Succ Zero) ambient mp))
        (substTy Zero (termRepl f) (actTyAt (lenEntries g) (Succ Zero) ambient d))
        (OpenTrailBody f g ambient body)

-- | Unfold the original fixed point in the current open substitution.
unfoldTrailO ::
    forall sig.
    foreach (g :: List Entry) (ambient :: SubList) (a :: Ty) (tm :: TermMode) (mp :: Ty) (d :: Ty) (body :: Expr) ->
    Step
        sig
        g
        (actEAt (lenEntries g) Zero ambient (EFix a (ELam tm mp d body)))
        (OpenTrailUnfold (actEAt (lenEntries g) Zero ambient (EFix a (ELam tm mp d body))) g ambient tm mp d body)
unfoldTrailO g ambient a tm mp d body =
    case actEAtFix (lenEntries g) Zero ambient a (ELam tm mp d body) of
        Refl -> case actEAtLam (lenEntries g) (Succ Zero) ambient tm mp d body of
            Refl -> SFix

-- | One beta step binds the scrutinee while leaving the trailing lambdas bound.
betaTrailO ::
    foreach (g :: List Entry) (ambient :: SubList) (f :: Expr) (tm :: TermMode) (mp :: Ty) (d :: Ty) (body :: Expr) (w :: Expr) ->
    NonCastSteps
        sig
        g
        (EApp (OpenTrailUnfold f g ambient tm mp d body) w)
        (actEAt (lenEntries g) Zero (bindArg w (bindArg f ambient)) body)
betaTrailO _ _ f _ _ _ _ _ =
    case shiftReflect Zero f of
        Refl -> NCSStep Refl SBeta NCSRefl

-- | The result of applying the fixed point to its scrutinee in the current world.
type OpenCallAt :: Sig -> RoleTable -> SkelTy -> SubList -> Ty -> TermMode -> Ty -> Ty -> List LamB -> Ty -> Ty -> List DataFixAlt -> Wk -> List Entry -> Expr -> Type
newtype OpenCallAt sig rt sk ambient a tm mp dom bs q r alts w g v
    = OpenCallAt
        ( OpenCall
            sig
            rt
            sk
            g
            (actEAt (lenEntries g) Zero (wkSL w ambient) (dataFix a dom tm mp bs q r alts))
            (OpenTrailUnfold (actEAt (lenEntries g) Zero (wkSL w ambient) (dataFix a dom tm mp bs q r alts)) g (wkSL w ambient) tm mp dom (StructuralBody bs q r alts))
            v
        )

-- | A source-indexed leaf builder for a curried call.
type OpenBuildLeaf sig rt g ambient root a tm mp dom bs q r alts sks skB leaf =
    forall w first v.
    World sig w first g ->
    Is v ->
    HasType sig first v (wkTyAt w Zero root) ->
    (forall w2 final. World sig w2 final first -> leaf (compWk w2 w) final (wkEAt w2 Zero v)) ->
    TypedTrailLeafO
        sig
        rt
        first
        (bindArg v (bindArg (actEAt (lenEntries first) Zero (wkSL w ambient) (dataFix a dom tm mp bs q r alts)) (wkSL w ambient)))
        (shiftLamBs (Succ Zero) bs)
        sks
        skB
        (ECase q (EVar (lamsLen Zero bs)) r (dataFixAlts (lamsLen Zero bs) alts))

-- | Unfold at the current world, preserving the trailing lambdas.
buildCurriedTrailO ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (source :: List Entry) (ambient :: SubList) (domain :: Ty) (result :: Ty) ->
    foreach (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) (sks :: List SkelTy) (skB :: SkelTy) ->
    WfSig sig ->
    RolesSig sig rt ->
    PairedTrail (shiftLamBs (Succ Zero) bs) sks ->
    SemSub sig rt g ambient source ->
    HasType sig source (dataFix a dom tm mp bs q r alts) (TArr tmA mfA mpA domain result) ->
    OpenBuildLeaf sig rt g ambient (actTyAt (lenEntries g) Zero ambient domain) a tm mp dom bs q r alts sks skB leaf ->
    BuildTrailCall sig g (actTyAt (lenEntries g) Zero ambient domain) leaf (OpenCallAt sig rt (skArrs sks skB) ambient a tm mp dom bs q r alts)
buildCurriedTrailO sig rt g source ambient domain result a dom tm mp bs q r alts tmA mfA mpA sks skB ws rsig paired ss df build wd iv@(Is v) dv later =
    case wd of
        World we _ _ _ -> case worldWk wd of
            Is w -> case worldTarget g wd of
                Is first ->
                    let n = lenEntries first
                        sourceTerm = dataFix a dom tm mp bs q r alts
                        ambient1 = wkSL w ambient
                        f = actEAt n Zero ambient1 sourceTerm
                        t = lamsLen Zero bs
                        trail = shiftLamBs (Succ Zero) bs
                        cas = ECase q (EVar t) r (dataFixAlts t alts)
                        body = lamsE trail cas
                        step = unfoldTrailO @sig first ambient1 a tm mp dom body
                        df' = hasTypeSubstList sig first source ambient1 [] sourceTerm (semSubToSubOk (semSubWk sig rt rsig g source ambient wd ss)) df
                     in case wkActTy g Zero ambient domain we of
                            Refl -> case actTyAtArr n Zero ambient1 tmA mfA mpA domain result of
                                Refl -> case activeFixNotCast n ambient1 a dom tm mp body of
                                    Refl -> case stepTarget sig first f step of
                                        Is lam ->
                                            let unfold = NCSStep Refl step NCSRefl
                                                dl = preserveNcs sig first ws f lam df' unfold
                                             in OpenCallAt
                                                    ( trailCallO
                                                        sig
                                                        rt
                                                        first
                                                        f
                                                        lam
                                                        v
                                                        (bindArg v (bindArg f ambient1))
                                                        trail
                                                        cas
                                                        sks
                                                        skB
                                                        ws
                                                        paired
                                                        unfold
                                                        (betaTrailO first ambient1 f tm mp dom body v)
                                                        (TyApp dl dv)
                                                        (build wd iv dv later)
                                                    )

-- | A neutral scrutinee blocks the case after the same beta steps as a constructor.
neutralTrailLeaf ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (ambient :: SubList) (root :: Ty) (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (sks :: List SkelTy) (skB :: SkelTy) ->
    FixAltScope (lamsLen Zero bs) alts ->
    OpenBuildLeaf sig rt g ambient root a tm mp dom bs q r alts sks skB (OpenNeutralView sig)
neutralTrailLeaf sig rt g ambient _ a dom tm mp bs q r alts _ skB scope wd (Is v) _ delayed final target given _ =
    case worldWk wd of
        Is w1 -> case worldTarget g wd of
            Is first ->
                let orig = dataFix a dom tm mp bs q r alts
                    ambient1 = wkSL w1 ambient
                    trail = shiftLamBs (Succ Zero) bs
                    sl = bindArg v (bindArg (actEAt (lenEntries first) Zero ambient1 orig) ambient1)
                 in case trailValuesO first sl (worldHere wd) given of
                        TrailValuesO wd2 (Is terms) args Refl -> case worldWk wd2 of
                            Is w2 ->
                                let n = lenEntries final
                                    ambient2 = wkSL (compWk w2 w1) ambient
                                    v2 = wkEAt w2 Zero v
                                    f2 = actEAt n Zero ambient2 orig
                                    ys = bindArgs terms SLNil
                                    dep = Succ (lenSL ys)
                                 in case lenBindArgs SLNil trail terms args of
                                        Refl -> case lamsLenShift Zero (Succ Zero) bs of
                                            Refl -> case openCaseAfterArguments n target ys v2 f2 ambient2 (lamsLen Zero bs) q r alts (rerootTrailArgs first ambient orig w1 v terms wd2) Refl scope of
                                                Refl -> case delayed wd2 of
                                                    OpenNeutralView nr ->
                                                        reflectDataCaseAt
                                                            sig
                                                            rt
                                                            skB
                                                            ys
                                                            (actTyAt n (Succ dep) ambient2 q)
                                                            (actTyAt n (Succ dep) ambient2 r)
                                                            (actStructuralAlts n dep ambient2 alts)
                                                            v2
                                                            f2
                                                            nr

-- | Instantiating a fixed point leaves its outer constructor intact.
activeFixNotCast ::
    foreach (n :: Nat) (sl :: SubList) (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (body :: Expr) ->
    isCast (actEAt n Zero sl (EFix a (ELam tm mp dom body))) :~: False
activeFixNotCast n sl a dom tm mp body =
    case actEAtFix n Zero sl a (ELam tm mp dom body) of Refl -> Refl
