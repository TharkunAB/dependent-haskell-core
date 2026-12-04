{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Checked module environments for the second kernel.

A 'CheckedDefs' environment records a telescope of checked (or explicitly
assumed) top-level definitions extending a well-formed signature. Checked
entries store both their verified types and their verified bodies; transparent
entries also expose their defining nominal equality @TVar Zero ~ shiftTy Zero
(reflect e)@ so downstream bindings can unfold the body without re-checking it.

See Note [Checked module environments].
-}
module DHCore.Dep.Env (
    EnvMode (..),
    CheckedDefs (..),
    checkedDefsWf (..),
    checkedDefsSize (..),
    ClosedTerm (..),
    closeStepDef (..),
    closeStepTransparent (..),
    closeCheckedDefs (..),
    CheckedExt (..),
    TransparentExt (..),
    extendAssumedIn (..),
    extendCheckedIn (..),
    extendTransparentIn (..),
) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Check (CheckRoles, InferredIn (..), checkRuntimeTypeIn, synthInContext)
import DHCore.Dep.Context (Insert (InsZ))
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Force (derivSize, runtimeTypeSize)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Meta (reflectKind)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), tySubst, under)
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    Ty (..),
    cohEvidence (..),
    reflect (..),
    shiftE (..),
    shiftRArg (..),
    shiftTy (..),
    substE (..),
    substTy (..),
 )
import DHCore.Dep.Typing (CoHas (..), Entry (..), HasKind (..), HasType (..), LookupEntry (..), RuntimeType, lenCtx (..), shiftEntry (..), substEntry (..))
import DHCore.Dep.Weaken (kindWk)
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Checked module environments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A checked module environment pairs a validated signature with a telescope of
top-level declarations. Each entry has one of three forms:

1. 'DefAssumed': only the declaration type was checked; its body is outside the
   checked subset and is recorded as an explicit assumption ('WithAssumptions').
2. 'DefChecked': both the declaration type and its body were verified by the
   kernel. Downstream bindings refer to the entry as an opaque 'ETerm' variable
   without re-checking its body.
3. 'DefTransparent': both the declaration type and its body were verified, and
   the extended telescope binds both the retained variable ('ERet a') and the
   nominal unfolding equality @TVar Zero ~ shiftTy Zero (reflect e)@ ('ECoer').

'closeCheckedDefs' proves soundness for assumption-free environments
('CheckedDefs Complete'): substituting each verified body (and discharging each
transparent unfolding equality with 'CRefl') transforms any derivation
@HasType sig g body r@ into a closed derivation @HasType sig [] body' r'@ in
the core typing judgment. Progress, preservation, coercion consistency, and
erasure therefore carry over without changing the core specification.
-}

-- | Whether every binding in an environment carries a verified body.
data EnvMode = Complete | WithAssumptions

-- | A telescope of checked or assumed top-level definitions over a signature.
type CheckedDefs :: EnvMode -> Sig -> List Entry -> Type
data CheckedDefs m sig g where
    -- | The empty definition telescope.
    DefsEmpty :: CheckedDefs Complete sig []
    -- | An assumed declaration whose body is outside the checked subset.
    DefAssumed ::
        Is (a :: Ty) ->
        RuntimeType sig g a ->
        CheckedDefs m sig g ->
        CheckedDefs WithAssumptions sig (ETerm a : g)
    -- | A verified opaque definition storing its checked body and derivation.
    DefChecked ::
        Is (a :: Ty) ->
        Is (e :: Expr) ->
        RuntimeType sig g a ->
        HasType sig g e a ->
        CheckedDefs m sig g ->
        CheckedDefs m sig (ETerm a : g)
    -- | A verified transparent definition storing its checked body and
    -- exposing its nominal unfolding equality in the telescope.
    DefTransparent ::
        Is (a :: Ty) ->
        Is (e :: Expr) ->
        RuntimeType sig g a ->
        HasType sig g e a ->
        CheckedDefs m sig g ->
        CheckedDefs m sig (ECoer (TVar Zero) (shiftTy Zero (reflect e)) : ERet a : g)

-- | Every checked definition telescope yields a well-formed local context.
checkedDefsWf ::
    forall (m :: EnvMode).
    foreach (sig :: Sig) (g :: List Entry) ->
    CheckedDefs m sig g ->
    WfCtx sig g
checkedDefsWf _ [] DefsEmpty = EmptyCtx
checkedDefsWf sig (_ : g) (DefAssumed _ rt rest) =
    ExtendCtx (TermEntry rt) (checkedDefsWf sig g rest)
checkedDefsWf sig (_ : g) (DefChecked _ _ rt _ rest) =
    ExtendCtx (TermEntry rt) (checkedDefsWf sig g rest)
checkedDefsWf sig (_ : _ : g) (DefTransparent _ (Is e) rt de rest) =
    let wg = checkedDefsWf sig g rest
        wfRet = ExtendCtx (RetEntry rt) wg
        wfNom = NomEntry (KVarR EHere) (kindWk sig Zero g (reflect e) InsZ (reflectKind sig g e de))
     in ExtendCtx wfNom wfRet

-- | Force every derivation stored inside a 'CheckedDefs' environment.
checkedDefsSize :: CheckedDefs m sig g -> Int
checkedDefsSize DefsEmpty = 1
checkedDefsSize (DefAssumed _ rt rest) = 1 + runtimeTypeSize rt + checkedDefsSize rest
checkedDefsSize (DefChecked _ _ rt de rest) = 1 + runtimeTypeSize rt + derivSize de + checkedDefsSize rest
checkedDefsSize (DefTransparent _ _ rt de rest) = 1 + runtimeTypeSize rt + derivSize de + checkedDefsSize rest

-- | A closed expression together with its verified typing derivation in the empty context.
type ClosedTerm :: Sig -> Type
data ClosedTerm sig where
    ClosedTerm :: Is (e :: Expr) -> Is (a :: Ty) -> HasType sig [] e a -> ClosedTerm sig

-- | Eliminate one opaque 'DefChecked' entry by substituting its verified body.
closeStepDef ::
    forall (r :: Ty).
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (e :: Expr) (body :: Expr) ->
    HasType sig g e a ->
    HasType sig (ETerm a : g) body r ->
    HasType
        sig
        g
        (substE Zero (cohEvidence (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e) body)
        (substTy Zero (cohEvidence (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e) r)
closeStepDef sig g a e body de d =
    tySubst
        sig
        Zero
        (ETerm a : g)
        g
        (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))))
        e
        body
        (SZ (Is (ETerm a)) (HitTerm (Is e) de))
        d

-- | Eliminate one transparent 'DefTransparent' entry by substituting its verified
-- body into the equality binder and discharging the resulting reflexive coercion.
closeStepTransparent ::
    forall (r :: Ty).
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (e :: Expr) (body :: Expr) ->
    HasType sig g e a ->
    HasType sig (ECoer (TVar Zero) (shiftTy Zero (reflect e)) : ERet a : g) body r ->
    HasType
        sig
        g
        ( substE
            Zero
            ( cohEvidence
                (RANom (CoRefl (reflect e)))
                (ETy (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
            )
            ( substE
                (Succ Zero)
                ( cohEvidence
                    (shiftRArg Zero (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))))
                    (shiftE Zero e)
                )
                body
            )
        )
        ( substTy
            Zero
            ( cohEvidence
                (RANom (CoRefl (reflect e)))
                (ETy (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
            )
            ( substTy
                (Succ Zero)
                ( cohEvidence
                    (shiftRArg Zero (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))))
                    (shiftE Zero e)
                )
                r
            )
        )
closeStepTransparent sig g a e body de d =
    let sub0 = SZ (Is (ERet a)) (HitRet (Is e) de)
        sub1 = under @(ECoer (TVar Zero) (shiftTy Zero (reflect e))) sig Zero g sub0
        d1 =
            tySubst
                sig
                (Succ Zero)
                (ECoer (TVar Zero) (shiftTy Zero (reflect e)) : ERet a : g)
                ( substEntry
                    Zero
                    (cohEvidence (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e)
                    (ECoer (TVar Zero) (shiftTy Zero (reflect e)))
                    : g
                )
                (shiftRArg Zero (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))))
                (shiftE Zero e)
                body
                sub1
                d
     in case substShiftTy
            Zero
            (cohEvidence (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e)
            (reflect e) of
            Refl ->
                tySubst
                    sig
                    Zero
                    (ECoer (reflect e) (reflect e) : g)
                    g
                    (RANom (CoRefl (reflect e)))
                    (ETy (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
                    ( substE
                        (Succ Zero)
                        ( cohEvidence
                            (shiftRArg Zero (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))))
                            (shiftE Zero e)
                        )
                        body
                    )
                    (SZ (Is (ECoer (reflect e) (reflect e))) (HitCoer (Is (CoRefl (reflect e))) CRefl))
                    d1

-- | Close any expression typed in an assumption-free 'CheckedDefs' environment
-- to a closed well-typed expression in the empty context.
closeCheckedDefs ::
    foreach (sig :: Sig) (g :: List Entry) ->
    CheckedDefs Complete sig g ->
    foreach (body :: Expr) (r :: Ty) ->
    HasType sig g body r ->
    ClosedTerm sig
closeCheckedDefs _ [] DefsEmpty body r d = ClosedTerm (Is body) (Is r) d
closeCheckedDefs sig (_ : g) (DefChecked (Is a) (Is e) _ de rest) body r d =
    let s = cohEvidence (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e
     in closeCheckedDefs sig g rest (substE Zero s body) (substTy Zero s r) (closeStepDef sig g a e body de d)
closeCheckedDefs sig (_ : _ : g) (DefTransparent (Is a) (Is e) _ de rest) body r d =
    let s1 =
            cohEvidence
                (shiftRArg Zero (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))))
                (shiftE Zero e)
        s2 =
            cohEvidence
                (RANom (CoRefl (reflect e)))
                (ETy (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
     in closeCheckedDefs
            sig
            g
            rest
            (substE Zero s2 (substE (Succ Zero) s1 body))
            (substTy Zero s2 (substTy (Succ Zero) s1 r))
            (closeStepTransparent sig g a e body de d)

-- | Result of checking one opaque binding against a finite telescope.
type CheckedExt :: Sig -> forall (n :: Nat) -> IC.Context n -> I.Ty (IC.Local n) -> I.Expr (IC.Local n) -> Type
data CheckedExt sig n g t e where
    CheckedExt ::
        WfCtx sig (IC.forgetContext (IC.Extend (IC.TermVar t) g)) ->
        RuntimeType sig (IC.forgetContext g) (I.forgetTy t) ->
        HasType sig (IC.forgetContext g) (I.forgetE e) (I.forgetTy t) ->
        CheckedExt sig n g t e

-- | Result of checking one transparent binding against a finite telescope.
type TransparentExt :: Sig -> forall (n :: Nat) -> IC.Context n -> I.Ty (IC.Local n) -> I.Expr (IC.Local n) -> Type
data TransparentExt sig n g t e where
    TransparentExt ::
        Is (g2 :: IC.Context (Succ (Succ n))) ->
        IC.forgetContext g2 :~: ECoer (TVar Zero) (shiftTy Zero (reflect (I.forgetE e))) : ERet (I.forgetTy t) : IC.forgetContext g ->
        WfCtx sig (IC.forgetContext g2) ->
        RuntimeType sig (IC.forgetContext g) (I.forgetTy t) ->
        HasType sig (IC.forgetContext g) (I.forgetE e) (I.forgetTy t) ->
        TransparentExt sig n g t e

-- | Validate an assumed declaration type against the checked finite telescope.
extendAssumedIn ::
    forall {n :: Nat}.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: IC.Context n) ->
    WfCtx sig (IC.forgetContext g) ->
    foreach (t :: I.Ty (IC.Local n)) ->
    Maybe (RuntimeType sig (IC.forgetContext g) (I.forgetTy t))
extendAssumedIn sig cr g wg t = checkRuntimeTypeIn sig cr g wg t

-- | Check an opaque definition against its declared type and extend the finite telescope.
extendCheckedIn ::
    forall {n :: Nat}.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: IC.Context n) ->
    WfCtx sig (IC.forgetContext g) ->
    foreach (t :: I.Ty (IC.Local n)) (e :: I.Expr (IC.Local n)) ->
    Maybe (CheckedExt sig n g t e)
extendCheckedIn sig cr g wg t e =
    checkRuntimeTypeIn sig cr g wg t >>=? \rt ->
        synthInContext sig cr g wg e >>=? \(InferredIn (Is actual) de) ->
            eqTy (I.forgetTy actual) (I.forgetTy t) >>=? \Refl ->
                Just (CheckedExt (ExtendCtx (TermEntry rt) wg) rt de)

-- | Check a transparent definition against its declared type and extend the
-- finite telescope with its retained variable and nominal unfolding equality.
extendTransparentIn ::
    forall {n :: Nat}.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: IC.Context n) ->
    WfCtx sig (IC.forgetContext g) ->
    foreach (t :: I.Ty (IC.Local n)) (e :: I.Expr (IC.Local n)) ->
    Maybe (TransparentExt sig n g t e)
extendTransparentIn sig cr g wg t e =
    checkRuntimeTypeIn sig cr g wg t >>=? \rt ->
        synthInContext sig cr g wg e >>=? \(InferredIn (Is actual) de) ->
            eqTy (I.forgetTy actual) (I.forgetTy t) >>=? \Refl ->
                case IC.contextLength g of
                    Refl ->
                        I.elaborateTy (Succ (lenCtx (IC.forgetContext g))) (Succ (lenCtx (IC.forgetContext g))) (shiftTy Zero (reflect (I.forgetE e))) >>=? \(I.ImageTy (Is rhs) Refl) ->
                            let wfRet = ExtendCtx (RetEntry rt) wg
                                wfNom = NomEntry (KVarR EHere) (kindWk sig Zero (IC.forgetContext g) (reflect (I.forgetE e)) InsZ (reflectKind sig (IC.forgetContext g) (I.forgetE e) de))
                             in Just (TransparentExt (Is (IC.Extend (IC.NominalVar (I.TVar FZ) rhs) (IC.Extend (IC.RetainedVar t) g))) Refl (ExtendCtx wfNom wfRet) rt de)
