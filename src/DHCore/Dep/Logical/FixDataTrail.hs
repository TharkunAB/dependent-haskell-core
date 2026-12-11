{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Interpret the actual argument telescope of a structural call.
module DHCore.Dep.Logical.FixDataTrail (
    TrailArgsC (..),
    PairedTrail (..),
    TypedTrail (..),
    trailLambdaC,
    trailTypingC,
    argOfArrow,
    applyTrailLambda,
    closeTrailArgsSub,
    ClosedTrailArgsSub (..),
    shiftLiftTrail,
    appendScrutinee,
) where

import DHCore.Arith (LE (LEZero))
import DHCore.Dep.AppendixC.Determinacy (tyUnique)
import DHCore.Dep.Lemmas (shiftShiftTy)
import DHCore.Dep.Logical.FixDataSteps (bindArg (..), caseArgsLength, scrutineeLength)
import DHCore.Dep.Logical.FixNat (TelLeaf (..), TelRed (..), appSL (..), arrDomKind, arrsTy (..), closeCbs (..), closeTAtAppendShift, closeTAtShiftNCancel, lamsRed, skArrs (..), skels (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsE (..), lamsLen (..), shiftLamBs (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.NbE (CloseSub (..), Red0, Red1 (..), SemHit (..), SubList (..), closeEAt (..), closeEAtLam, closeEntryAtTerm, closeTAt (..), preserveNcs)
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime)
import DHCore.Dep.Logical.Skeleton (SkelTy)
import DHCore.Dep.Logical.SubAction (lenSL (..))
import DHCore.Dep.Logical.Typing (Level (L0), LogicalRuntimeType (..))
import DHCore.Dep.Sig (Is (..), RoleTable, Sig)
import DHCore.Dep.Syntax (Expr (..), Ty (TArr), shiftTy (..), shiftTyN (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), NonCastSteps (..), Step (..), WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A term and its relation for each binder, in application order.
type TrailArgsC :: Sig -> RoleTable -> SubList -> List LamB -> List SkelTy -> SubList -> Type
data TrailArgsC sig rt sl bs sks target where
    TrailDoneC :: TrailArgsC sig rt sl [] [] sl
    TrailTermC ::
        Is u ->
        HasType sig [] u (closeTAt Zero sl a) ->
        Red0 sig rt sk u ->
        TrailArgsC sig rt (bindArg u sl) bs sks target ->
        TrailArgsC sig rt sl (MkLamB tm mp a : bs) (sk : sks) target

-- | The logical leaf under the substitution supplied by the actual arguments.
type TrailLeafC sig rt sl bs sks skB branch =
    foreach (target :: SubList) ->
    TrailArgsC sig rt sl bs sks target ->
    Red0 sig rt skB (closeEAt Zero target branch)

-- | One domain skeleton accompanies each argument binder.
type PairedTrail :: List LamB -> List SkelTy -> Type
data PairedTrail bs sks where
    TrailEnd :: PairedTrail [] []
    TrailNext :: PairedTrail bs sks -> PairedTrail (b : bs) (sk : sks)

-- | The body is reducible when its leaf is reducible for each related argument list.
trailTelC ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (bs :: List LamB) (sks :: List SkelTy) (skB :: SkelTy) (branch :: Expr) ->
    PairedTrail bs sks ->
    TrailLeafC sig rt sl bs sks skB branch ->
    TelRed sig rt bs sks skB sl (LeafE branch)
trailTelC _ _ sl [] [] _ _ TrailEnd leaf = TRLeaf (leaf sl TrailDoneC)
trailTelC sig rt sl (MkLamB _ _ _ : bs) (_ : sks) skB branch (TrailNext paired) leaf =
    TRCons
        ( \(Is u) du ru ->
            trailTelC
                sig
                rt
                (bindArg u sl)
                bs
                sks
                skB
                branch
                paired
                (\target rest -> leaf target (TrailTermC (Is u) du ru rest))
        )

-- | Apply the closed lambda relation while retaining each argument at the leaf.
trailLambdaC ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (bs :: List LamB) (sks :: List SkelTy) (skB :: SkelTy) (branch :: Expr) ->
    PairedTrail bs sks ->
    TrailLeafC sig rt sl bs sks skB branch ->
    Red0 sig rt (skArrs sks skB) (closeEAt Zero sl (lamsE bs branch))
trailLambdaC sig rt sl bs sks skB branch paired leaf =
    lamsRed sig rt bs sks skB sl branch (trailTelC sig rt sl bs sks skB branch paired leaf)

-- | The kernel typing of the fully applied branch.
type TypedTrail :: Sig -> List Entry -> Expr -> Type
data TypedTrail sig g e where
    TypedTrail :: HasType sig g e a -> TypedTrail sig g e

-- | A term lambda applied to an argument with its declared type.
applyTrailLambda ::
    HasType sig g (ELam tm mp a body) t ->
    HasType sig g u a ->
    TypedTrail sig g (EApp (ELam tm mp a body) u)
applyTrailLambda d@(TyLam _ _ _ _) du = TypedTrail (TyApp d du)

-- | Preserve the typing through the checked trailing applications.
trailTypingC ::
    foreach (sig :: Sig) (sl :: SubList) (bs :: List LamB) (branch :: Expr) ->
    WfSig sig ->
    HasType sig [] (closeEAt Zero sl (lamsE bs branch)) a ->
    TrailArgsC sig rt sl bs sks target ->
    TypedTrail sig [] (closeEAt Zero target branch)
trailTypingC _ _ [] _ _ dt TrailDoneC = TypedTrail dt
trailTypingC sig sl (MkLamB tm mp a : bs) branch ws df (TrailTermC (Is u) du _ rest) =
    let body = lamsE bs branch
        arg = closeTAt Zero sl a
        mult = closeTAt Zero sl mp
        opened = closeEAt (Succ Zero) sl body
        app = EApp (ELam tm mult arg opened) u
        target = closeEAt Zero (bindArg u sl) body
     in case closeEAtLam Zero sl tm mp a body of
            Refl -> case applyTrailLambda df du of
                TypedTrail da ->
                    trailTypingC
                        sig
                        (bindArg u sl)
                        bs
                        branch
                        ws
                        (preserveNcs sig ws app target da (NCSStep Refl SBeta NCSRefl))
                        rest

-- | The extra shift in the runtime syntax accounts for the recursive binder.
shiftLiftTy :: foreach (k :: Nat) (t :: Ty) -> shiftTy k (shiftTyN k t) :~: shiftTyN (Succ k) t
shiftLiftTy Zero _ = Refl
shiftLiftTy (Succ k) t =
    case shiftShiftTy @Zero @k LEZero (shiftTyN k t) of
        Refl -> case shiftLiftTy k t of Refl -> Refl

-- | Insert the recursive binder in the telescope's annotations.
shiftLiftTrail :: foreach (k :: Nat) (bs :: List LamB) -> shiftLamBs k (telLift k bs) :~: telLift (Succ k) bs
shiftLiftTrail _ [] = Refl
shiftLiftTrail k (MkLamB _ mp a : bs) =
    case shiftLiftTy k mp of
        Refl -> case shiftLiftTy k a of
            Refl -> case shiftLiftTrail (Succ k) bs of Refl -> Refl

-- | The materialized arguments above the scrutinee and their source substitution.
type ClosedTrailArgsSub :: Sig -> RoleTable -> List Entry -> SubList -> Nat -> Expr -> Expr -> SubList -> Type
data ClosedTrailArgsSub sig rt g ambient k v f final where
    ClosedTrailArgsSub ::
        Is ys ->
        lenSL ys :~: k ->
        appSL ys (bindArg v (bindArg f SLNil)) :~: final ->
        CloseSub sig rt g (appSL ys (bindArg v ambient)) ->
        ClosedTrailArgsSub sig rt g ambient k v f final

-- | Extend the source substitution in the same argument order as the active case.
closeTrailArgsSub ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (ambient :: SubList) (ys :: SubList) (v :: Expr) (f :: Expr) (bs :: List LamB) (r :: Ty) ->
    LogicalRuntimeType sig [] L0 (arrsTy (closeCbs Zero ambient bs) (closeTAt Zero ambient r)) ->
    CloseSub sig rt g (appSL ys (bindArg v ambient)) ->
    TrailArgsC sig rt (appSL ys (bindArg v (bindArg f SLNil))) (telLift (Succ (Succ (lenSL ys))) (closeCbs Zero ambient bs)) (skels sig rt (closeCbs Zero ambient bs)) final ->
    ClosedTrailArgsSub sig rt (telCtx (telLift (Succ (lenSL ys)) bs) g) ambient (lamsLen (lenSL ys) bs) v f final
closeTrailArgsSub _ _ _ _ ys _ _ [] _ _ cs TrailDoneC = ClosedTrailArgsSub (Is ys) Refl Refl cs
closeTrailArgsSub sig rt g ambient ys v f (MkLamB _ _ a : bs) r karr cs (TrailTermC (Is u) du ru rest) =
    let source = appSL ys (bindArg v ambient)
        execution = appSL ys (bindArg v (bindArg f SLNil))
        depth = Succ (lenSL ys)
     in case caseArgsLength ys v f of
            Refl -> case closeTAtShiftNCancel execution (closeTAt Zero ambient a) of
                Refl -> case closeEntryAtTerm Zero source (shiftTyN depth a) of
                    Refl -> case appendScrutinee ys v ambient of
                        Refl -> case scrutineeLength ys v of
                            Refl -> case closeTAtAppendShift (appSL ys (bindArg v SLNil)) ambient a of
                                Refl ->
                                    closeTrailArgsSub
                                        sig
                                        rt
                                        (ETerm (shiftTyN depth a) : g)
                                        ambient
                                        (bindArg u ys)
                                        v
                                        f
                                        bs
                                        r
                                        (arrCodRuntime karr)
                                        (CSCons cs (SHTerm (Is u) du (R1Base (LLiftedResult (arrDomKind karr)) ru)))
                                        rest

-- | The original ambient list is below all supplied arguments.
appendScrutinee ::
    foreach (ys :: SubList) (v :: Expr) (ambient :: SubList) ->
    appSL ys (bindArg v ambient) :~: appSL (appSL ys (bindArg v SLNil)) ambient
appendScrutinee SLNil _ _ = Refl
appendScrutinee (SLCons _ _ ys) v ambient = case appendScrutinee ys v ambient of Refl -> Refl

-- | The kernel assigns a term argument the domain of the ordinary arrow.
argOfArrow :: HasType sig g f (TArr tm mf mp a b) -> HasType sig g (EApp f u) t -> HasType sig g u a
argOfArrow df (TyApp df' du) = case tyUnique df df' of Refl -> du
argOfArrow df (TyAppR df' _) = case tyUnique df df' of {}
