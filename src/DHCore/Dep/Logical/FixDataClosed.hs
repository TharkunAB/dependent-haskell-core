{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Lift the typed closed leaf to a call of the curried structural function.
module DHCore.Dep.Logical.FixDataClosed (TypedTrailLeafC, trailCallC) where

import DHCore.Dep.Logical.FixDataApplication (ClosedCall (..))
import DHCore.Dep.Logical.FixDataSteps (UnfoldedDataFixAt, argsSteps, betaScrutineeAt, bindArg (..))
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, dataFixAlts (..))
import DHCore.Dep.Logical.FixDataTrail (PairedTrail, TrailArgsC, TypedTrail (..), trailLambdaC, trailTypingC)
import DHCore.Dep.Logical.FixNat (skArrs (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB, lamsE (..), lamsLen (..), shiftLamBs (..))
import DHCore.Dep.Logical.NbE (Red0, SubList (..), closeEAt (..), preserveNcs, red0Expand)
import DHCore.Dep.Logical.Skeleton (SkelTy)
import DHCore.Dep.Logical.SubAction (actEAt (..), closeEAtEq)
import DHCore.Dep.Sig (RoleTable, Sig)
import DHCore.Dep.Syntax (Expr (..), TermMode, Ty, shiftRepl (..), substE (..), substTy (..), termRepl (..))
import DHCore.Dep.Typing (HasType, NonCastSteps, WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The logical leaf under the related arguments and its kernel typing.
type TypedTrailLeafC sig rt sl bs sks skB branch =
    forall t.
    foreach (target :: SubList) ->
    TrailArgsC sig rt sl bs sks target ->
    HasType sig [] (closeEAt Zero target branch) t ->
    Red0 sig rt skB (closeEAt Zero target branch)

-- | Unfold, bind the scrutinee and use the case proof after trailing applications.
trailCallC ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Expr) (d :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (w :: Expr) ->
    foreach (sks :: List SkelTy) (skB :: SkelTy) ->
    WfSig sig ->
    PairedTrail (shiftLamBs (Succ Zero) bs) sks ->
    NonCastSteps sig [] f (UnfoldedDataFixAt f tm mp d bs q r alts) ->
    HasType sig [] (EApp (UnfoldedDataFixAt f tm mp d bs q r alts) w) t ->
    TypedTrailLeafC sig rt (bindArg w (bindArg f SLNil)) (shiftLamBs (Succ Zero) bs) sks skB (ECase q (EVar (lamsLen Zero bs)) r (dataFixAlts (lamsLen Zero bs) alts)) ->
    ClosedCall sig rt (skArrs sks skB) f (UnfoldedDataFixAt f tm mp d bs q r alts) w
trailCallC sig rt f d tm mp bs q r alts w sks skB ws paired unfold dApp leaf =
    let sl = bindArg w (bindArg f SLNil)
        cas = ECase q (EVar (lamsLen Zero bs)) r (dataFixAlts (lamsLen Zero bs) alts)
        trail = shiftLamBs (Succ Zero) bs
        body = lamsE trail cas
        sk = skArrs sks skB
        src = EApp (ELam tm (substTy Zero (termRepl f) mp) (substTy Zero (termRepl f) d) (substE (Succ Zero) (shiftRepl Zero (termRepl f)) body)) w
     in case closeEAtEq Zero sl body of
            Refl ->
                let dLam = preserveNcs sig ws src (actEAt Zero Zero sl body) dApp (betaScrutineeAt f d tm mp bs q r alts w)
                    red =
                        trailLambdaC
                            sig
                            rt
                            sl
                            trail
                            sks
                            skB
                            cas
                            paired
                            ( \target argProof -> case trailTypingC sig sl trail cas ws dLam argProof of
                                TypedTrail dt -> leaf target argProof dt
                            )
                    out = red0Expand sig rt sk (betaScrutineeAt f d tm mp bs q r alts w) red
                 in ClosedCall (red0Expand sig rt sk (argsSteps [w] unfold) out) out
