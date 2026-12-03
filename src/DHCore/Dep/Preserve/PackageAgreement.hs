{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Consequences of an arbitrary closed coercion between existential endpoints.
module DHCore.Dep.Preserve.PackageAgreement (PackageAgreement (..), packageAgreement (..), markerJoin (..), instantiatedPayload (..), erasedPackWitness (..)) where

import DHCore.Dep.Erase (eraseInstTy, eraseKind (..), eraseTy (..), eraseUnreflect)
import DHCore.Dep.Par
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | The erased kind and open payloads have joins and both visibility flags agree.
type PackageAgreement :: Sig -> RoleTable -> ExistsFlag -> Kind -> Ty -> ExistsFlag -> Kind -> Ty -> Type
data PackageAgreement sig rt f k b h k' b' where
    PackageAgreement :: f :~: h -> JoinRep sig rt (eraseKind k) (eraseKind k') -> JoinRep sig rt (eraseTy b) (eraseTy b') -> PackageAgreement sig rt f k b h k' b'

sameFlag :: foreach (f :: ExistsFlag) (h :: ExistsFlag) -> existsFlagTag f :~: existsFlagTag h -> f :~: h
sameFlag ExplicitExists ExplicitExists _ = Refl
sameFlag ImplicitExists ImplicitExists _ = Refl
sameFlag ExplicitExists ImplicitExists p = case p of {}
sameFlag ImplicitExists ExplicitExists p = case p of {}

-- | Recover the formation components from the interpretation of a package equality.
packageAgreement ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: ExistsFlag) (k :: Kind) (b :: Ty) (h :: ExistsFlag) (k' :: Kind) (b' :: Ty) ->
    JoinRep sig rt (eraseTy (TExists f k b)) (eraseTy (TExists h k' b')) -> PackageAgreement sig rt f k b h k' b'
packageAgreement sig rt f k b h k' b' j =
    case nodeJoinRepSucc sig rt [eraseKind k, UBind (eraseTy b)] [eraseKind k', UBind (eraseTy b')] j of
        NodeJoinRepSucc (ACons2 jk (ACons2 jb ANil2)) -> PackageAgreement (sameFlag f h Refl) jk (bindJoinRep jb)

-- | Both binder kinds support the same constant-body universal marker.
markerJoin ::
    foreach (sig :: Sig) (rt :: RoleTable) (k :: Kind) (k' :: Kind) ->
    PackageAgreement sig rt f k b h k' b' ->
    JoinRep sig rt (eraseTy (TAll (TTm (EMatch Unmatchable)) k TMatchability)) (eraseTy (TAll (TTm (EMatch Unmatchable)) k' TMatchability))
markerJoin sig rt k k' (PackageAgreement _ jk _) =
    joinRepNodeSucc
        sig
        rt
        (Succ Zero)
        Zero
        [UNom (eraseTy (TTm (EMatch Unmatchable))), eraseKind k, UBind (eraseTy TMatchability)]
        [UNom (eraseTy (TTm (EMatch Unmatchable))), eraseKind k', UBind (eraseTy TMatchability)]
        (ACons2 joinRepRefl (ACons2 jk (ACons2 joinRepRefl ANil2)))

-- | Instantiate related open payloads at any two witnesses with the same erasure.
instantiatedPayload ::
    foreach (sig :: Sig) (rt :: RoleTable) (b :: Ty) (b' :: Ty) (w :: Ty) (w' :: Ty) ->
    PackageAgreement sig rt f k b h k' b' ->
    eraseTy w :~: eraseTy w' ->
    JoinRep sig rt (eraseTy (instTy b w)) (eraseTy (instTy b' w'))
instantiatedPayload sig rt b b' w w' (PackageAgreement _ _ jb) Refl =
    case eraseInstTy b w of
        Refl -> case eraseInstTy b' w' of
            Refl -> joinRepSubst sig rt Zero (eraseTy w) (eraseTy b) (eraseTy b') jb

-- | The target witness has the same consistency erasure for every binder kind.
erasedPackWitness :: foreach (k :: Kind) (w :: Ty) (co :: RCo) -> eraseTy w :~: eraseTy (adjustPackWitness k w co)
erasedPackWitness KType _ _ = Refl
erasedPackWitness (KUnboxed _) _ _ = Refl
erasedPackWitness (KTy _) w _ = case eraseUnreflect w of Refl -> Refl
erasedPackWitness (KFun _ _ _) _ _ = Refl
