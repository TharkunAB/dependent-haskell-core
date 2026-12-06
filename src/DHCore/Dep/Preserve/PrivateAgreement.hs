{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The erased type witness of a package computation that reaches a WHNF.
module DHCore.Dep.Preserve.PrivateAgreement (revealedWitness (..), revealedField (..), revealedAdjustedField (..)) where

import DHCore.Dep.Erase (eraseE (..), eraseInstTy, eraseTy (..), erasedPackWitness)
import DHCore.Dep.Par
import DHCore.Dep.Step (StepsTo, stepTarget)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Lift all steps of one package occurrence under a projection.
projectTrace ::
    foreach (sig :: Sig) (g :: List Entry) (p :: Expr) (arm :: U) ->
    StepsTo sig g p q ->
    ParNomStar sig (UOpen (eraseE p) arm) (UOpen (eraseE q) arm)
projectTrace _ _ _ _ StarRefl = StarRefl
projectTrace sig g p arm (StarStep s rest) = case stepTarget sig g p s of
    Is next -> StarStep (PNOpen (stepParNom sig p s) (parNomRefl arm)) (projectTrace sig g next arm rest)

-- | A trace to an actual package determines the nominal private witness.
revealedWitness ::
    foreach (sig :: Sig) (g :: List Entry) (orig :: Expr) (current :: Expr) (w :: Ty) (payload :: Expr) ->
    StepsTo sig g orig current ->
    eraseE current :~: UPack (eraseTy w) (eraseE payload) ->
    ParNomStar sig (UOpen (eraseE orig) (UVar (Succ Zero))) (eraseTy w)
revealedWitness sig g orig _ w payload trace Refl = case substShiftU Zero (eraseE payload) (eraseTy w) of
    Refl ->
        starTrans
            (projectTrace sig g orig (UVar (Succ Zero)) trace)
            (starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE payload)) PNVar))

-- | Substitute the whole witness trace at all occurrences in one fixed schema.
inSchema ::
    foreach (w :: U) (body :: U) ->
    ParNomStar sig w w' ->
    ParNomStar sig (substU Zero w body) (substU Zero w' body)
inSchema _ _ StarRefl = StarRefl
inSchema w body (StarStep step rest) = case parNomTarget w step of
    Is w2 -> StarStep (parNomSubst Zero w step body (parNomRefl body)) (inSchema w2 body rest)

-- | The payload at the actual witness meets the same schema at the suspended witness.
revealedField ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (orig :: Expr) (current :: Expr) (w :: Ty) (payload :: Expr) (schema :: Ty) ->
    StepsTo sig g orig current ->
    eraseE current :~: UPack (eraseTy w) (eraseE payload) ->
    JoinRep sig rt (substU Zero (eraseTy w) (eraseTy schema)) (substU Zero (UOpen (eraseE orig) (UVar (Succ Zero))) (eraseTy schema))
revealedField sig rt g orig current w payload schema trace proof =
    let token = UOpen (eraseE orig) (UVar (Succ Zero))
        body = eraseTy schema
        ret = revealedWitness sig g orig current w payload trace proof
     in joinNomToRep sig rt (substU Zero (eraseTy w) body) (substU Zero token body) (MkJoin StarRefl (inSchema token body ret))

{- | At a changed function kind the target field uses the adjusted witness.
The witness-kind cast preserves the nominal erasure of the observed witness.
-}
revealedAdjustedField ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (orig :: Expr) (current :: Expr) (k :: Kind) (marker :: RCo) (w :: Ty) (payload :: Expr) (b :: Ty) ->
    StepsTo sig g orig current ->
    eraseE current :~: UPack (eraseTy w) (eraseE payload) ->
    JoinRep sig rt (eraseTy (instTy b (adjustPackWitness k w marker))) (eraseTy (instTy b (THidden orig)))
revealedAdjustedField sig rt g orig current k marker w payload b trace concrete = case eraseInstTy b (adjustPackWitness k w marker) of
    Refl -> case eraseInstTy b (THidden orig) of
        Refl -> case erasedPackWitness k w marker of
            Refl -> revealedField sig rt g orig current w payload b trace concrete
