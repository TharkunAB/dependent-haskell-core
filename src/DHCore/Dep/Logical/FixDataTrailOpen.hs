{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Track the actual arguments of a curried call through future worlds.
module DHCore.Dep.Logical.FixDataTrailOpen (TrailArgsO, TrailValuesO (..), OpenTrailSub (..), trailValuesO, trailTelO, trailLambdaO, trailTypingO, openTrailSub, wkTrailSub) where

import DHCore.Arith (plusZero)
import DHCore.Dep.Logical.FixDataSteps (LamArgs (..), bindArg (..), bindArgs (..))
import DHCore.Dep.Logical.FixDataTrail (PairedTrail (..), TypedTrail (..), applyTrailLambda)
import DHCore.Dep.Logical.FixNat (TelLeaf (..), appSL (..), arrDomKind, arrsTy (..), skArrs (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsE (..), lamsLen (..), shiftLamBs (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..))
import DHCore.Dep.Logical.Open.FixNatFund (InvRes (..), TelInv, invStep, skelsAct (..))
import DHCore.Dep.Logical.Open.FixNatN (TelRedO (..), dropTyF, lenWkSL, wkRArgAtK, wkSLApp)
import DHCore.Dep.Logical.Open.FundBase (semSubExt, worldHere)
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime)
import DHCore.Dep.Logical.Open.Mono (skelWkRuntime)
import DHCore.Dep.Logical.Open.Relation (ArrValO (..), Red0O, Red1O (..), RedArrO (..), World (..), red0Expand, worldComp, worldOk, worldTarget, worldWk)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub, wkActE, wkActTy, wkRArgAt (..), wkSL (..), wkSLId)
import DHCore.Dep.Logical.Open.Steps (preserveNcs)
import DHCore.Dep.Logical.Skeleton (SkelTy)
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actEAtLam)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (Wk (..), compWk (..), wkCompE, wkCompRArgs, wkEAt (..), wkRArgsAt (..))
import DHCore.Dep.Logical.WkCommute (wkEntryAtTerm)
import DHCore.Dep.Logical.WkTyping (hasTypeWkOk, logicalRuntimeWkOk)
import DHCore.Dep.Sig (Is (..), RoleTable, Sig)
import DHCore.Dep.Subst (Hit (HitTerm))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), TermMode (..), Ty (..), shiftTyN (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), NonCastSteps (..), RolesSig, Star (..), Step (..), WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The worlds, terms, and relations of the ordinary argument applications.
type TrailArgsO :: Sig -> RoleTable -> List Entry -> SubList -> List LamB -> List SkelTy -> List Entry -> SubList -> Type
data TrailArgsO sig rt g sl bs sks target final where
    TrailDoneO :: TrailArgsO sig rt g sl [] [] g sl
    TrailTermO ::
        World sig w g' g ->
        Is u ->
        HasType sig g' u (actTyAt (lenEntries g') Zero (wkSL w sl) a) ->
        Red0O sig rt sk g' u ->
        TrailArgsO sig rt g' (bindArg u (wkSL w sl)) bs sks target final ->
        TrailArgsO sig rt g sl (MkLamB tm mp a : bs) (sk : sks) target final

-- | The logical leaf under the arguments supplied along the world chain.
type TrailLeafO sig rt g sl bs sks skB branch =
    foreach (target :: List Entry) (final :: SubList) ->
    TrailArgsO sig rt g sl bs sks target final ->
    Red0O sig rt skB target (actEAt (lenEntries target) Zero final branch)

-- | Build the open telescope relation from the related arguments at its leaf.
trailTelO ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (bs :: List LamB) (sks :: List SkelTy) (skB :: SkelTy) (branch :: Expr) ->
    PairedTrail bs sks ->
    TrailLeafO sig rt g sl bs sks skB branch ->
    TelRedO sig rt bs sks skB g sl (LeafE branch)
trailTelO _ _ g sl [] [] _ _ TrailEnd leaf = TROLeaf (leaf g sl TrailDoneO)
trailTelO sig rt g sl (MkLamB _ _ _ : bs) (_ : sks) skB branch (TrailNext paired) leaf =
    TROCons
        ( \wd iu@(Is u) du ru -> case worldWk wd of
            Is w -> case worldTarget g wd of
                Is g' ->
                    trailTelO
                        sig
                        rt
                        g'
                        (bindArg u (wkSL w sl))
                        bs
                        sks
                        skB
                        branch
                        paired
                        (\target final rest -> leaf target final (TrailTermO wd iu du ru rest))
        )

-- | Apply the open lambda relation, preserving each step of the world chain.
trailLambdaO ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (bs :: List LamB) (sks :: List SkelTy) (skB :: SkelTy) (branch :: Expr) ->
    TelRedO sig rt bs sks skB g sl (LeafE branch) ->
    Red0O sig rt (skArrs sks skB) g (actEAt (lenEntries g) Zero sl (lamsE bs branch))
trailLambdaO _ _ _ _ [] [] _ _ (TROLeaf r) = r
trailLambdaO sig rt g sl (MkLamB tm mp a : bs) (_ : sks) skB branch (TROCons next) =
    let body = lamsE bs branch
        n = lenEntries g
        mp' = actTyAt n Zero sl mp
        a' = actTyAt n Zero sl a
        body' = actEAt n (Succ Zero) sl body
     in case actEAtLam n Zero sl tm mp a body of
            Refl ->
                RedArrO
                    (Is (ELam tm mp' a' body'))
                    (AVBareLam (Is tm) (Is mp') (Is a') (Is body') StarRefl)
                    ( \wd iu@(Is u) dApp ru -> case wd of
                        World we _ _ _ -> case worldWk wd of
                            Is w -> case worldTarget g wd of
                                Is g' -> case wkActE g Zero sl (ELam tm mp a body) we of
                                    Refl -> case actEAtLam (lenEntries g') Zero (wkSL w sl) tm mp a body of
                                        Refl ->
                                            red0Expand
                                                sig
                                                rt
                                                (skArrs sks skB)
                                                (NCSStep Refl SBeta NCSRefl)
                                                (trailLambdaO sig rt g' (bindArg u (wkSL w sl)) bs sks skB branch (next wd iu (argOfLambda dApp) ru))
                    )

-- | The kernel derives the argument type from the lambda's annotation.
argOfLambda :: HasType sig g (EApp (ELam tm mp a b) u) r -> HasType sig g u a
argOfLambda (TyApp (TyLam _ _ _ _) du) = du
argOfLambda (TyAppR dLam _) = case dLam of {}

-- | The singleton-list action is the action on one coercion argument.
wkOneArg ::
    foreach (w :: Wk) (c :: Nat) (k :: RArg) ->
    wkRArgsAt w c [k] :~: [wkRArgAt w c k]
wkOneArg WkId _ _ = Refl
wkOneArg (WkStep w) c k = case wkOneArg w c k of Refl -> Refl
wkOneArg (WkLift w) c k = wkOneArg w (Succ c) k

-- | Successive weakenings compose on a substitution.
wkTrailSub ::
    foreach (w1 :: Wk) (w2 :: Wk) (sl :: SubList) ->
    wkSL (compWk w1 w2) sl :~: wkSL w1 (wkSL w2 sl)
wkTrailSub _ _ SLNil = Refl
wkTrailSub w1 w2 (SLCons k e rest) =
    case wkCompRArgs w1 w2 Zero [k] of
        Refl -> case wkOneArg w2 Zero k of
            Refl -> case wkOneArg w1 Zero (wkRArgAt w2 Zero k) of
                Refl -> case wkOneArg (compWk w1 w2) Zero k of
                    Refl -> case wkCompE w1 w2 Zero e of
                        Refl -> case wkTrailSub w1 w2 rest of Refl -> Refl

-- | The final world and the arguments, expressed in that world.
type TrailValuesO :: Sig -> List Entry -> SubList -> List LamB -> List Entry -> SubList -> Type
data TrailValuesO sig g sl bs target final where
    TrailValuesO ::
        World sig w target g ->
        Is es ->
        LamArgs bs es ->
        bindArgs es (wkSL w sl) :~: final ->
        TrailValuesO sig g sl bs target final

-- | Collapse the world chain without changing the order of the applications.
trailValuesO ::
    foreach (g :: List Entry) (sl :: SubList) ->
    World sig WkId g g ->
    TrailArgsO sig rt g sl bs sks target final ->
    TrailValuesO sig g sl bs target final
trailValuesO _ sl world TrailDoneO =
    case wkSLId sl of
        Refl -> TrailValuesO world (Is []) NoArgs Refl
trailValuesO g sl _ (TrailTermO wd (Is u) _ _ rest) =
    case worldWk wd of
        Is w -> case worldTarget g wd of
            Is g' -> case trailValuesO g' (bindArg u (wkSL w sl)) (worldHere wd) rest of
                TrailValuesO lastWorld (Is es) args Refl ->
                    case worldWk lastWorld of
                        Is w' -> case wkRArgAtK w' Zero of
                            Refl -> case wkTrailSub w' w sl of
                                Refl -> TrailValuesO (worldComp lastWorld wd) (Is (wkEAt w' Zero u : es)) (OneArg args) Refl

-- | Preserve the typing through each world extension and beta step.
trailTypingO ::
    foreach (sig :: Sig) (g :: List Entry) (sl :: SubList) (bs :: List LamB) (branch :: Expr) ->
    WfSig sig ->
    HasType sig g (actEAt (lenEntries g) Zero sl (lamsE bs branch)) a ->
    TrailArgsO sig rt g sl bs sks target final ->
    TypedTrail sig target (actEAt (lenEntries target) Zero final branch)
trailTypingO _ _ _ [] _ _ dt TrailDoneO = TypedTrail dt
trailTypingO sig g sl (MkLamB tm mp a : bs) branch ws df (TrailTermO wd (Is u) du _ rest) =
    let body = lamsE bs branch
        source = ELam tm mp a body
     in case worldWk wd of
            Is w -> case worldTarget g wd of
                Is g' -> case wd of
                    World we _ _ _ -> case wkActE g Zero sl source we of
                        Refl ->
                            let sl' = wkSL w sl
                                n = lenEntries g'
                                arg = actTyAt n Zero sl' a
                                mult = actTyAt n Zero sl' mp
                                opened = actEAt n (Succ Zero) sl' body
                                app = EApp (ELam tm mult arg opened) u
                                target = actEAt n Zero (bindArg u sl') body
                                df' = hasTypeWkOk sig w g (actEAt (lenEntries g) Zero sl source) (worldOk wd) df
                             in case actEAtLam n Zero sl' tm mp a body of
                                    Refl -> case applyTrailLambda df' du of
                                        TypedTrail da ->
                                            trailTypingO
                                                sig
                                                g'
                                                (bindArg u sl')
                                                bs
                                                branch
                                                ws
                                                (preserveNcs sig g' ws app target da (NCSStep Refl SBeta NCSRefl))
                                                rest

-- | The source and runtime lists agree apart from the recursive binder.
type OpenTrailSub :: Sig -> RoleTable -> List Entry -> List Entry -> List Entry -> SubList -> Nat -> Expr -> Expr -> SubList -> Type
data OpenTrailSub sig rt start target source ambient k v f final where
    OpenTrailSub ::
        World sig w target start ->
        Is selected ->
        lenSL selected :~: k ->
        appSL selected (bindArg (wkEAt w Zero v) (bindArg (wkEAt w Zero f) (wkSL w ambient))) :~: final ->
        SemSub sig rt target (appSL selected (bindArg (wkEAt w Zero v) (wkSL w ambient))) source ->
        OpenTrailSub sig rt start target source ambient k v f final

-- | Reuse the related arguments at the worlds where the caller supplied them.
openTrailSub ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (home :: List Entry) (root :: SubList) (src :: List Entry) (start :: List Entry) (ambient :: SubList) (ys :: SubList) (v :: Expr) (f :: Expr) (bs :: List LamB) (r :: Ty) ->
    LogicalRuntimeType sig g L0 (arrsTy bs r) ->
    World sig WkId start start ->
    TelInv sig rt g home root start (appSL ys (bindArg v ambient)) (Succ (lenSL ys)) ->
    SemSub sig rt start (appSL ys (bindArg v ambient)) src ->
    TrailArgsO
        sig
        rt
        start
        (appSL ys (bindArg v (bindArg f ambient)))
        (shiftLamBs (Succ (lenSL ys)) (telLift (Succ (lenSL ys)) bs))
        (skelsAct sig rt (lenEntries home) root bs)
        target
        final ->
    OpenTrailSub sig rt start target (telCtx (telLift (Succ (lenSL ys)) bs) src) ambient (lamsLen (lenSL ys) bs) v f final
openTrailSub _ _ _ _ _ _ _ _ ambient ys _ _ [] _ _ wd _ ss TrailDoneO =
    case wkSLId ambient of Refl -> OpenTrailSub wd (Is ys) Refl Refl ss
openTrailSub sig rt rsig g home root src start ambient ys v f (MkLamB _ _ a : bs) r karr _ inv ss (TrailTermO wd iu@(Is u) du ru rest) =
    case wd of
        World we _ _ _ -> case worldWk wd of
            Is w -> case worldTarget start wd of
                Is next ->
                    let dummy = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                        now = appSL ys (bindArg v ambient)
                        aSrc = shiftTyN (Succ (lenSL ys)) a
                        aNow = actTyAt (lenEntries start) Zero now aSrc
                        v' = wkEAt w Zero v
                        f' = wkEAt w Zero f
                        ambient' = wkSL w ambient
                        ys' = bindArg u (wkSL w ys)
                     in case wkSLApp w ys (bindArg v ambient) of
                            Refl -> case wkSLApp w ys (bindArg v (bindArg f ambient)) of
                                Refl -> case wkRArgAtK w Zero of
                                    Refl -> case lenWkSL w ys of
                                        Refl -> case plusZero (Succ (lenSL ys)) of
                                            Refl -> case dropTyF (lenEntries next) Zero (wkSL w ys) dummy v' dummy f' ambient' aSrc of
                                                Refl -> case inv (Is a) (LLiftedResult (arrDomKind karr)) of
                                                    InvRes ka eq -> case wkActTy start Zero now aSrc we of
                                                        Refl -> case wkEntryAtTerm @Zero @(actTyAt (lenEntries start) Zero now aSrc) w of
                                                            Refl -> case skelWkRuntime sig rt rsig w start aNow wd ka of
                                                                Refl -> case eq of
                                                                    Refl -> case openTrailSub
                                                                        sig
                                                                        rt
                                                                        rsig
                                                                        g
                                                                        home
                                                                        root
                                                                        (ETerm aSrc : src)
                                                                        next
                                                                        ambient'
                                                                        ys'
                                                                        v'
                                                                        f'
                                                                        bs
                                                                        r
                                                                        (arrCodRuntime karr)
                                                                        (worldHere wd)
                                                                        (invStep sig rt rsig home root start now (Succ (lenSL ys)) dummy u wd inv)
                                                                        ( semSubExt
                                                                            sig
                                                                            rt
                                                                            rsig
                                                                            start
                                                                            src
                                                                            now
                                                                            (ETerm aSrc)
                                                                            wd
                                                                            ss
                                                                            (SemHitO (HitTerm iu du) LTHTerm (SPTerm (R1Base (logicalRuntimeWkOk sig w start aNow (worldOk wd) ka) ru)))
                                                                        )
                                                                        rest of
                                                                        OpenTrailSub past finalYs n eqFinal finalSub -> case worldWk past of
                                                                            Is w' -> case wkCompE w' w Zero v of
                                                                                Refl -> case wkCompE w' w Zero f of
                                                                                    Refl -> case wkTrailSub w' w ambient of
                                                                                        Refl -> OpenTrailSub (worldComp past wd) finalYs n eqFinal finalSub
