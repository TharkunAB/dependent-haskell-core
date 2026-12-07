{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Exact two-to-one typed and runtime observation of the vector's successor constructor.
module DHCore.Dep.ScopedSelector.Selection (Exact (..), selectVec (..)) where

import DHCore.Dep.EraseThm.Step
import DHCore.Dep.ScopedSelector.Scope
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

type VecCon d i ts k co h t = ECon d i ts [TagTyK, TagCo, TagTm, TagTm] [k] [RANom co] [h, t]
type Source schema w d i ts k co h t r arms = EUnpackCase schema (EPack schema w (VecCon d i ts k co h t)) (shiftTy Zero (shiftTy Zero r)) arms

-- | A selected arm retains its position after erasing and closing the private binders.
position ::
    foreach (p :: Expr) (arms :: List Expr) ->
    Lookup arms i alt ->
    Lookup (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))) i (ClosedR p alt)
position _ (_ : _) LHere = LHere
position p (_ : as) (LThere h) = LThere (position p as h)

-- | The stored witness is erased at every branch of an ordinary case.
eraseWitness ::
    foreach (w :: Ty) (arms :: List Expr) ->
    AltsOk sig (EType ki : g) q arms cs ts r ->
    eraseTerms (substEs Zero (typeRepl w) arms) :~: substRTerms Zero RAbsurd (eraseTerms arms)
eraseWitness w arms ds = case eraseSubstEs Zero (typeRepl w) arms of
    Refl -> go w arms ds
  where
    go ::
        foreach (a :: Ty) (es :: List Expr) ->
        AltsOk sg (EType j : ctx) qm es cons args ret ->
        substRTerms Zero (eraseTerm (unreflect a)) (eraseTerms es) :~: substRTerms Zero RAbsurd (eraseTerms es)
    go _ [] AltsNil = Refl
    go a (e : es) (AltsCons _ de ds') = case irrelSubst Zero (eraseTerm (unreflect a)) e (AtIrrelType EHere) de of
        Refl -> case go a es ds' of Refl -> Refl

-- | Both simulations have the exact same scoped target.
data Exact (sig :: Sig) (g :: List Entry) (p :: Expr) (src :: Expr) (r :: Ty) where
    Exact ::
        Is target ->
        StepsTo sig ctx src target ->
        Scope sig g p target r ->
        RStep (ClosedR p src) (ClosedR p target) ->
        (forall u. RStep (ClosedR p src) u -> u :~: ClosedR p target) ->
        Exact sig g p src r

-- | Return the selected typed arm and its exact closed runtime step.
selectVec ::
    foreach (sig :: Sig) (g :: List Entry) (p :: Expr) (schema :: Ty) (w :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (k :: Ty) (co :: Co) (h :: Expr) (t :: Expr) (r :: Ty) (arms :: List Expr) ->
    Scope sig g p (Source schema w d i ts k co h t r arms) r -> Exact sig g p (Source schema w d i ts k co h t r arms) r
selectVec sig g p schema w d i ts k co h t r arms scope@(Scope _ _ _ (TyUnpackCase _ _ _ _ _ _ _ da)) =
    case observe sig g schema w d i ts [TagTyK, TagCo, TagTm, TagTm] [k] [RANom co] [h, t] r arms (ReadyErased EraseTyK (ReadyErased EraseCo (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)))) scope of
        Selected target (FromCase _ at) steps ds -> case eraseWitness w arms da of
            Refl ->
                let ready = ReadyErased EraseTyK (ReadyErased EraseCo (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)))
                    step = RSCase ready (position p (substEs Zero (typeRepl w) arms) at)
                 in Exact target steps ds step (\other -> rStepUnique other step)
