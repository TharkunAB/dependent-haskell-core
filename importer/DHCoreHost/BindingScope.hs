{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Each imported declaration is checked in the telescope of the preceding bindings.
module DHCoreHost.BindingScope (Scope, empty, extend, infer) where

import DHCore.Dep.Check (CheckRoles, InferredIn (..), extendTermContext, synthInContext)
import DHCore.Dep.Force (derivSize)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as C
import DHCore.Dep.LocalContext (WfCtx (..))
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Syntax (Ty)
import Data.Nat.Dependent (Nat (..))

-- | A failed declaration invalidates the same prefix for each later expression.
data Scope (n :: Nat) where
    Scope :: foreach (sig :: Sig) (g :: C.Context n) -> CheckRoles sig -> Maybe (WfCtx sig (C.forgetContext g)) -> Scope n

-- | Begin with the empty, well-formed telescope.
empty :: foreach (sig :: Sig) -> CheckRoles sig -> Scope Zero
empty sig cr = Scope sig C.Empty cr (Just EmptyCtx)

-- | Keep the validation of the new declaration lazy until a binding needs this prefix.
extend :: forall {n :: Nat}. Scope n -> foreach (t :: I.Ty (C.Local n)) -> Scope (Succ n)
extend (Scope sig g cr parent) t =
    Scope sig (C.Extend (C.TermVar t) g) cr (parent >>= \wg -> extendTermContext sig cr g wg t)

-- | Infer the type and force the original typing derivation.
infer :: forall {n :: Nat}. Scope n -> foreach (e :: I.Expr (C.Local n)) -> Maybe Ty
infer (Scope sig g cr scope) e = case scope of
    Nothing -> Nothing
    Just wg -> case synthInContext sig cr g wg e of
        Just (InferredIn (Is a) d) | derivSize d > 0 -> Just (I.forgetTy a)
        _ -> Nothing
