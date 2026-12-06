{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Certificate for an ordinary selector applied to a transformed existential constructor.
module DHCore.Dep.ScopedSelector (Certificate (..), certifySelector (..)) where

import DHCore.Dep.Check (CheckRoles, check)
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.EraseThm.Step (RStep)
import DHCore.Dep.ScopedSelector.Consistency (plugConsistency)
import DHCore.Dep.ScopedSelector.Runtime (plugErasure)
import DHCore.Dep.ScopedSelector.Scope
import DHCore.Dep.ScopedSelector.Selection (Exact (..), selectVec)
import DHCore.Dep.ScopedSelector.Suffix (Result (..), Suffix, certify)
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped (U (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The selected and outer expressions are linked by the checked local suffix.
data Certificate sig g p producer frame r where
    Certified ::
        Is out ->
        HasType sig g out r ->
        Is target ->
        StepsTo sig ctx (Plug producer frame) target ->
        Scope sig g p target r ->
        RStep (ClosedR p (Plug producer frame)) (ClosedR p target) ->
        Suffix sig g p target r out ->
        Certificate sig g p producer frame r

{- Note [Fused observation of a transformed package]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The constructor has an existential index, an equation, and two lazy fields.
The original package need not reach a value. Keep the witness and payload
bound while moving the observer below them. The case selects its actual
arm. Each subsequent beta step has an exact runtime step and a checked
typed target. The exit drops both private binders only when reopening the
candidate outer result recovers the complete residual expression.
-}

-- | Validate the exposed producer, selector, and beta sequence independently.
certifySelector ::
    foreach (fuel :: Nat) (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (input :: Ty) (p :: Expr) (output :: Ty) (producer :: Expr) (frame :: Expr) (r :: Ty) ->
    Maybe (Certificate sig g p producer frame r)
certifySelector fuel sig cr g (TExists f ki body) p output producer frame r
    | constructorPack producer = do
        dp <- check sig cr g p (TExists f ki body)
        de <- check sig cr (ETerm body : EType ki : g) producer (shiftTy Zero (shiftTy Zero output))
        df <- check sig cr (ETerm output : g) frame (shiftTy Zero r)
        let local = plug sig g producer output r frame (Scope (Is ki) (Is body) dp de) df
            source = substE Zero (termRepl producer) (shiftE (Succ Zero) (shiftE (Succ Zero) frame))
            witness = UOpen (eraseE p) (UVar (Succ Zero))
            field = UOpen (eraseE p) (UVar Zero)
        Exact (Is target) st dt step _ <- select sig g p source r local
        Result out dout suffix <- certify fuel sig cr g p target r dt
        pure (plugErasure p producer frame `seq` plugConsistency witness field producer frame `seq` Certified out dout (Is target) st dt step suffix)
certifySelector _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Match an explicit pack whose payload is a constructor application.
constructorPack :: Expr -> Bool
constructorPack (EPack _ _ ECon{}) = True
constructorPack _ = False

-- | Check the result type, package annotation and telescope of the exposed selector.
select :: foreach (sig :: Sig) (g :: List Entry) (p :: Expr) (source :: Expr) (r :: Ty) -> Scope sig g p source r -> Maybe (Exact sig g p source r)
select sig g p (EUnpackCase schema (EPack declared w (ECon d i ts [TagTyK, TagCo, TagTm, TagTm] [k] [RANom co] [h, t])) result arms) r local = do
    Refl <- eqTy schema declared
    Refl <- eqTy result (shiftTy Zero (shiftTy Zero r))
    pure (selectVec sig g p schema w d i ts k co h t r arms local)
select _ _ _ _ _ _ = Nothing
