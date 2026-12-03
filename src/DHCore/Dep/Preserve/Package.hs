{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Transport a package payload using the universal premise of existential congruence.
module DHCore.Dep.Preserve.Package (PackageView (..), transportScoped (..)) where

import DHCore.Dep.Complete (SameKindTag (..), rClosedAllSameKind)
import DHCore.Dep.Eq (eqKind (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Meta (unreflectTyping)
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), kindSubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- | A closed package at the target schema. The two retained terms give
the witness and the suspended payload. Erasing the payload gives exactly
the erasure of the original expression.
-}
type PackageView :: Sig -> Kind -> Ty -> Expr -> Type
data PackageView sig k b original where
    PackageView ::
        Is w ->
        Is e ->
        HasKind sig [] w k ->
        HasType sig [] e (instTy b w) ->
        eraseTerm e :~: eraseTerm original ->
        PackageView sig k b original

-- | Cast the payload after checking the target schema at its new witness.
castPayload ::
    foreach (sig :: Sig) (k :: Kind) (b :: Ty) (w :: Ty) (e :: Expr) (co :: RCo) ->
    HasKind sig (EType k : []) b KType ->
    HasKind sig [] w k ->
    HasType sig [] e source ->
    RCoHas sig [] co source (instTy b w) ->
    PackageView sig k b e
castPayload sig k b w e co kb kw de dc =
    let resultKind = kindSubst sig Zero [EType k] [] (CoRefl unitBody) (unreflect w) b (SZ (Is (EType k)) (HitType (Is w) kw)) kb
     in PackageView (Is w) (Is (ECastR e co)) kw (TyCastR de dc resultKind) Refl

{- Note [Transport through a scoped existential coercion]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The payload starts at the source schema instantiated with the actual
witness. At equal kinds, instantiate the forward universal coercion.
At different index or function kinds, instantiate its symmetric form
and reverse the result. This leaves the source endpoint at the original
witness. Only the target witness carries a cast.
-}

{- | Transport an actual witness and payload through the checked universal
premise of a representational existential congruence.
-}
transportScoped ::
    foreach (sig :: Sig) (k1 :: Kind) (k2 :: Kind) (b2 :: Ty) (co :: RCo) (w :: Ty) (e :: Expr) ->
    WfSig sig ->
    RCoHas sig [] co (TAll (TTm (EMatch Unmatchable)) k1 b1) (TAll (TTm (EMatch Unmatchable)) k2 b2) ->
    HasKind sig [] (TAll (TTm (EMatch Unmatchable)) k2 b2) KType ->
    HasKind sig [] w k1 ->
    HasType sig [] e (instTy b1 w) ->
    PackageView sig k2 b2 e
transportScoped sig k1 k2 b2 co w e ws dc (KAll _ wk kb) kw de = case eqKind k1 k2 of
    Just Refl -> castPayload sig k2 b2 w e (RCoInst co w) kb kw de (RCInst dc kw)
    Nothing -> case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case rClosedAllSameKind sig rt co ws lr dc of
            SKType -> castPayload sig KType b2 w e (RCoInst co w) kb kw de (RCInst dc kw)
            SKTy -> case wk of
                WfKTy ka ->
                    let rev = RCoSym co
                        w2 = TTm (ECast (unreflect w) (CoSym (CoAllDom rev)))
                        kw2 = KTm (TyCast (unreflectTyping [] w kw) (CSym (CAllDom (RCSym dc))) ka) Refl
                     in castPayload sig k2 b2 w2 e (RCoSym (RCoInstK rev w)) kb kw2 de (RCSym (RCInstK (RCSym dc) kw))
            SKFun ->
                let rev = RCoSym co
                 in castPayload sig k2 b2 (TCast w rev) e (RCoSym (RCoInstArr rev w)) kb (KCast kw (RCSym dc)) de (RCSym (RCInstArr (RCSym dc) kw))
