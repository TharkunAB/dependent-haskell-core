{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Mixed expression-application spines, unified telescope application, and
application inversion (Eisenberg's thesis, Appendix C, Lemmas C.30 and C.31):

  * Mixed expression spine syntax ('ExprArg', 'applyExprSpine') and
    five-binder quantifier telescopes ('ExprTeleEntry', 'exprTeleTy') covering
    'TAll', 'TPi', 'TArr', 'TCoArr', and 'TCoArrR';
  * Lemma C.28 for expression spines ('exprTeleVecLen');
  * Lemma C.31 ('exprTeleApp', 'exprTeleAppSplit'): unified telescope
    application @f args : r[args/dom(Delta)]@ across all five application rules;
  * Lemma C.30 ('appSpineInvertSteps', 'appSpinePrefixType',
    'appSpineInvertKnown'): unconditional step-by-step inversion and exact
    known-telescope inversion (matching every thesis call site: C.41, C.60,
    S_KPush, and Consistency);
  * Machine-checked counterexample ('c30AppTyped', 'c30UnrestrictedFalse')
    proving that the unrestricted wording of thesis Lemma C.30 is false when
    instantiating a polymorphic variable of type @forall a. a@.

See Note [Mixed expression spines and the C.30 gap].
-}
module DHCore.Dep.AppendixC.AppSpine (
    -- * Mixed expression spines and quantifier telescopes
    ExprArg (..),
    ExprTeleEntry (..),
    applyExprArg (..),
    applyExprSpine (..),
    appendExprArgs (..),
    applyExprSpineAppend (..),
    lenExprArgs (..),
    wrapExprTeleEntry (..),
    exprTeleTy (..),
    appendExprTele (..),
    lenExprTele (..),
    substExprTeleEntry (..),
    exprEntryStepNat (..),
    exprEntryStepRepl (..),
    substExprTele (..),
    substExprTeleBody (..),
    substWrapExprTeleEntry (..),
    substExprTeleTy (..),
    lenSubstExprTele (..),
    exprArgRepl (..),
    stepTeleWithArg (..),
    stepBodyWithArg (..),
    applyExprTeleVals (..),

    -- * Heterogeneous expression argument vectors (C.28 and C.31)
    ExprTeleVecOk (..),
    exprTeleVecLen (..),
    exprTeleApp (..),
    exprTeleAppSplit (..),

    -- * Application inversion (Lemma C.30)
    AppStep (..),
    AppStepChain (..),
    AppSpineStepsInv (..),
    HasPrefixType (..),
    AppSpineKnownInv (..),
    appSpineChainApply (..),
    appSpineInvertStepsBase (..),
    appSpineInvertSteps (..),
    appSpinePrefixType (..),
    appChainToTeleVec (..),
    appSpineInvertKnown (..),

    -- * Machine-checked counterexample to unrestricted thesis Lemma C.30
    AppSpineUnrestrictedInv (..),
    c30Ctx (..),
    c30Head (..),
    c30ArgTy (..),
    c30Args (..),
    c30CtxWf (..),
    c30HeadTyped (..),
    c30AppTyped (..),
    c30UnrestrictedFalse (..),
) where

import DHCore.Dep.AppendixC.Determinacy (tyUnique)
import DHCore.Dep.EraseThm.Step (Absurd)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Syntax (
    Co,
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RCo,
    Repl,
    RetVis,
    TermMode (..),
    Ty (..),
    coerRepl (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    repRepl (..),
    shiftRepl (..),
    substKind (..),
    substTy (..),
    termRepl (..),
    typeRepl (..),
 )
import DHCore.Dep.Typing (
    CoHas,
    Entry (..),
    HasKind (..),
    HasType (..),
    LookupEntry (..),
    RCoHas,
    RuntimeType (..),
    Sig,
    WfKind (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Mixed expression spines and the C.30 gap]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Eisenberg's thesis (Appendix C, page 226) states two spine lemmas:

  * Lemma C.31 (Telescope application): if @f : Pi Delta. r@ and
    @args : Delta@, then @f args : r[args/dom(Delta)]@. 'exprTeleApp' proves
    this uniformly for all five expression application forms ('ETApp',
    dependent 'EApp', non-dependent 'EApp', 'ECoApp', and 'ECoAppR').

  * Lemma C.30 (Application inversion): if @f (args0, args1) : r@, then there
    exist @Delta@ and @r0@ such that @f args0 : Pi Delta. r0@, @args1 : Delta@,
    and @r = r0[args1/dom(Delta)]@.

As stated without restriction, Lemma C.30 is false in both Pico and this
kernel. On page 92 of the thesis, Pico explicitly admits Haskell's polymorphic
bottom type @forall a : Type. a@. For @f : forall a : Type. a@, the two-step
application @(f {Matchability -> Matchability}) Matchable : Matchability@ is
well typed, yet @f@ has a unique type (Lemma C.20) with only one outer
quantifier whose body is the type variable @a@, not a two-binder telescope
@Pi Delta. r0@. 'c30AppTyped' and 'c30UnrestrictedFalse' mechanize this
counterexample inside the kernel.

Every call site of Lemma C.30 in the thesis (Lemma C.41, Lemma C.60,
preservation case @S_KPush@, and consistency) relies on one of two sound
theorems that we prove unconditionally:

  1. 'appSpineInvertSteps' and 'appSpinePrefixType': every typed spine
     @f (args0, args1) : r@ splits into a well-typed prefix @f args0 : t0@
     followed by a typed step-by-step chain 'AppStepChain' through @args1@.
  2. 'appSpineInvertKnown': when the prefix @f args0@ already has a manifest
     telescope type @exprTeleTy ds r0@ of length matching @args1@ (as for
     every type-constant head @H {tau}@ in C.41, C.60, and @S_KPush@),
     @args1@ checks against @ds@ ('ExprTeleVecOk') and
     @r :~: applyExprTeleVals ds args1 r0@.
-}

--------------------------------------------------------------------------------
-- Part 1: Mixed expression spines and five-binder quantifier telescopes
--------------------------------------------------------------------------------

-- | One argument in a mixed expression-application spine.
data ExprArg
    = EATy Ty
    | EATM Expr
    | EACo Co
    | EARCo RCo
    deriving (Eq, Show)

-- | One binder in an expression-level quantifier telescope.
data ExprTeleEntry
    = ETeleAll TermMode Ty Kind
    | ETelePi TermMode RetVis Ty Ty
    | ETeleArr TermMode Ty Ty Ty
    | ETeleCo Ty Ty
    | ETeleRCo Ty Ty
    deriving (Eq, Show)

-- | Apply one expression argument to a head expression.
applyExprArg :: Expr -> ExprArg -> Expr
applyExprArg f (EATy t) = ETApp f t
applyExprArg f (EATM e) = EApp f e
applyExprArg f (EACo co) = ECoApp f co
applyExprArg f (EARCo rco) = ECoAppR f rco

-- | Apply a spine of expression arguments left-to-right.
applyExprSpine :: Expr -> List ExprArg -> Expr
applyExprSpine f [] = f
applyExprSpine f (a : as) = applyExprSpine (applyExprArg f a) as

-- | Concatenate two expression argument spines.
appendExprArgs :: List ExprArg -> List ExprArg -> List ExprArg
appendExprArgs [] as2 = as2
appendExprArgs (a : as1) as2 = a : appendExprArgs as1 as2

-- | Split 'applyExprSpine' across 'appendExprArgs'.
applyExprSpineAppend ::
    foreach (f :: Expr) (as1 :: List ExprArg) (as2 :: List ExprArg) ->
    applyExprSpine f (appendExprArgs as1 as2) :~: applyExprSpine (applyExprSpine f as1) as2
applyExprSpineAppend _ [] _ = Refl
applyExprSpineAppend f (a : as1) as2 = applyExprSpineAppend (applyExprArg f a) as1 as2

-- | Number of arguments in an expression spine.
lenExprArgs :: List ExprArg -> Nat
lenExprArgs [] = Zero
lenExprArgs (_ : as) = Succ (lenExprArgs as)

-- | Wrap a result type in a single expression telescope binder.
wrapExprTeleEntry :: ExprTeleEntry -> Ty -> Ty
wrapExprTeleEntry (ETeleAll tm mf k) r = TAll tm mf k r
wrapExprTeleEntry (ETelePi tm vis mp a) r = TPi tm vis mp a r
wrapExprTeleEntry (ETeleArr tm mf mp a) r = TArr tm mf mp a r
wrapExprTeleEntry (ETeleCo l rt) r = TCoArr l rt r
wrapExprTeleEntry (ETeleRCo l rt) r = TCoArrR l rt r

-- | Wrap a result type in an expression telescope (outermost binder first).
exprTeleTy :: List ExprTeleEntry -> Ty -> Ty
exprTeleTy [] r = r
exprTeleTy (d : ds) r = wrapExprTeleEntry d (exprTeleTy ds r)

-- | Concatenate two expression telescopes.
appendExprTele :: List ExprTeleEntry -> List ExprTeleEntry -> List ExprTeleEntry
appendExprTele [] ds2 = ds2
appendExprTele (d : ds1) ds2 = d : appendExprTele ds1 ds2

-- | Number of binders in an expression telescope.
lenExprTele :: List ExprTeleEntry -> Nat
lenExprTele [] = Zero
lenExprTele (_ : ds) = Succ (lenExprTele ds)

-- | Substitute at position @c@ into a single expression telescope binder.
substExprTeleEntry :: Nat -> Repl -> ExprTeleEntry -> ExprTeleEntry
substExprTeleEntry c s (ETeleAll tm mf k) = ETeleAll tm (substTy c s mf) (substKind c s k)
substExprTeleEntry c s (ETelePi tm vis mp a) = ETelePi tm vis (substTy c s mp) (substTy c s a)
substExprTeleEntry c s (ETeleArr tm mf mp a) = ETeleArr tm (substTy c s mf) (substTy c s mp) (substTy c s a)
substExprTeleEntry c s (ETeleCo l rt) = ETeleCo (substTy c s l) (substTy c s rt)
substExprTeleEntry c s (ETeleRCo l rt) = ETeleRCo (substTy c s l) (substTy c s rt)

-- | Advance substitution depth across an expression telescope binder ('ETeleArr' binds no variable).
exprEntryStepNat :: ExprTeleEntry -> Nat -> Nat
exprEntryStepNat (ETeleAll _ _ _) c = Succ c
exprEntryStepNat (ETelePi _ _ _ _) c = Succ c
exprEntryStepNat (ETeleArr _ _ _ _) c = c
exprEntryStepNat (ETeleCo _ _) c = Succ c
exprEntryStepNat (ETeleRCo _ _) c = Succ c

-- | Shift a replacement across an expression telescope binder ('ETeleArr' binds no variable).
exprEntryStepRepl :: ExprTeleEntry -> Repl -> Repl
exprEntryStepRepl (ETeleAll _ _ _) s = shiftRepl Zero s
exprEntryStepRepl (ETelePi _ _ _ _) s = shiftRepl Zero s
exprEntryStepRepl (ETeleArr _ _ _ _) s = s
exprEntryStepRepl (ETeleCo _ _) s = shiftRepl Zero s
exprEntryStepRepl (ETeleRCo _ _) s = shiftRepl Zero s

-- | Substitute at position @c@ into an expression telescope.
substExprTele :: Nat -> Repl -> List ExprTeleEntry -> List ExprTeleEntry
substExprTele _ _ [] = []
substExprTele c s (d : ds) =
    substExprTeleEntry c s d : substExprTele (exprEntryStepNat d c) (exprEntryStepRepl d s) ds

-- | Substitute at position @c@ into a result type sitting under an expression telescope.
substExprTeleBody :: Nat -> Repl -> List ExprTeleEntry -> Ty -> Ty
substExprTeleBody c s [] r = substTy c s r
substExprTeleBody c s (d : ds) r =
    substExprTeleBody (exprEntryStepNat d c) (exprEntryStepRepl d s) ds r

-- | Commute 'substTy' with 'wrapExprTeleEntry'.
substWrapExprTeleEntry ::
    foreach (c :: Nat) (s :: Repl) (d :: ExprTeleEntry) (r :: Ty) ->
    substTy c s (wrapExprTeleEntry d r)
        :~: wrapExprTeleEntry (substExprTeleEntry c s d) (substTy (exprEntryStepNat d c) (exprEntryStepRepl d s) r)
substWrapExprTeleEntry _ _ (ETeleAll _ _ _) _ = Refl
substWrapExprTeleEntry _ _ (ETelePi _ _ _ _) _ = Refl
substWrapExprTeleEntry _ _ (ETeleArr _ _ _ _) _ = Refl
substWrapExprTeleEntry _ _ (ETeleCo _ _) _ = Refl
substWrapExprTeleEntry _ _ (ETeleRCo _ _) _ = Refl

-- | Commute 'substTy' with 'exprTeleTy'.
substExprTeleTy ::
    foreach (c :: Nat) (s :: Repl) (ds :: List ExprTeleEntry) (r :: Ty) ->
    substTy c s (exprTeleTy ds r) :~: exprTeleTy (substExprTele c s ds) (substExprTeleBody c s ds r)
substExprTeleTy _ _ [] _ = Refl
substExprTeleTy c s (d : ds) r =
    case substWrapExprTeleEntry c s d (exprTeleTy ds r) of
        Refl -> case substExprTeleTy (exprEntryStepNat d c) (exprEntryStepRepl d s) ds r of
            Refl -> Refl

-- | 'substExprTele' preserves telescope length.
lenSubstExprTele ::
    foreach (c :: Nat) (s :: Repl) (ds :: List ExprTeleEntry) ->
    lenExprTele (substExprTele c s ds) :~: lenExprTele ds
lenSubstExprTele _ _ [] = Refl
lenSubstExprTele c s (d : ds) =
    case lenSubstExprTele (exprEntryStepNat d c) (exprEntryStepRepl d s) ds of
        Refl -> Refl

-- | Substitution replacement carried by one expression argument.
exprArgRepl :: ExprArg -> Repl
exprArgRepl (EATy t) = typeRepl t
exprArgRepl (EATM e) = termRepl e
exprArgRepl (EACo co) = coerRepl co
exprArgRepl (EARCo rco) = repRepl rco

-- | Advance a tail telescope after consuming binder @d@ with argument @a@.
stepTeleWithArg :: ExprTeleEntry -> ExprArg -> List ExprTeleEntry -> List ExprTeleEntry
stepTeleWithArg (ETeleAll _ _ _) a ds = substExprTele Zero (exprArgRepl a) ds
stepTeleWithArg (ETelePi _ _ _ _) a ds = substExprTele Zero (exprArgRepl a) ds
stepTeleWithArg (ETeleArr _ _ _ _) _ ds = ds
stepTeleWithArg (ETeleCo _ _) a ds = substExprTele Zero (exprArgRepl a) ds
stepTeleWithArg (ETeleRCo _ _) a ds = substExprTele Zero (exprArgRepl a) ds

-- | Advance a result type after consuming binder @d@ with argument @a@.
stepBodyWithArg :: ExprTeleEntry -> ExprArg -> List ExprTeleEntry -> Ty -> Ty
stepBodyWithArg (ETeleAll _ _ _) a ds r = substExprTeleBody Zero (exprArgRepl a) ds r
stepBodyWithArg (ETelePi _ _ _ _) a ds r = substExprTeleBody Zero (exprArgRepl a) ds r
stepBodyWithArg (ETeleArr _ _ _ _) _ _ r = r
stepBodyWithArg (ETeleCo _ _) a ds r = substExprTeleBody Zero (exprArgRepl a) ds r
stepBodyWithArg (ETeleRCo _ _) a ds r = substExprTeleBody Zero (exprArgRepl a) ds r

-- | Instantiate a result type @r@ under expression telescope @ds@ with spine @args@.
applyExprTeleVals :: List ExprTeleEntry -> List ExprArg -> Ty -> Ty
applyExprTeleVals [] _ r = r
applyExprTeleVals (_ : _) [] r = r
applyExprTeleVals (d : ds) (a : args) r =
    applyExprTeleVals (stepTeleWithArg d a ds) args (stepBodyWithArg d a ds r)

--------------------------------------------------------------------------------
-- Part 2: Heterogeneous expression argument vectors and Lemma C.31
--------------------------------------------------------------------------------

-- | @ExprTeleVecOk sig g args ds@: mixed expression spine @args@ checks against telescope @ds@.
type ExprTeleVecOk :: Sig -> List Entry -> List ExprArg -> List ExprTeleEntry -> Type
data ExprTeleVecOk sig g args ds where
    ETVNil :: ExprTeleVecOk sig g [] []
    ETVAll ::
        HasKind sig g t k ->
        ExprTeleVecOk sig g args (substExprTele Zero (typeRepl t) ds) ->
        ExprTeleVecOk sig g (EATy t : args) (ETeleAll tm mf k : ds)
    ETVPi ::
        HasType sig g e a ->
        ExprTeleVecOk sig g args (substExprTele Zero (termRepl e) ds) ->
        ExprTeleVecOk sig g (EATM e : args) (ETelePi tm vis mp a : ds)
    ETVArr ::
        HasType sig g e a ->
        ExprTeleVecOk sig g args ds ->
        ExprTeleVecOk sig g (EATM e : args) (ETeleArr tm mf mp a : ds)
    ETVCo ::
        CoHas sig g co l rt ->
        ExprTeleVecOk sig g args (substExprTele Zero (coerRepl co) ds) ->
        ExprTeleVecOk sig g (EACo co : args) (ETeleCo l rt : ds)
    ETVRCo ::
        RCoHas sig g rco l rt ->
        ExprTeleVecOk sig g args (substExprTele Zero (repRepl rco) ds) ->
        ExprTeleVecOk sig g (EARCo rco : args) (ETeleRCo l rt : ds)

-- | Lemma C.28 (Vector lengths) for mixed expression spines.
exprTeleVecLen ::
    foreach (sig :: Sig) (g :: List Entry) (args :: List ExprArg) (ds :: List ExprTeleEntry) ->
    ExprTeleVecOk sig g args ds ->
    lenExprArgs args :~: lenExprTele ds
exprTeleVecLen sig g args ds ok = case ok of
    ETVNil -> Refl
    ETVAll _ rest -> case args of
        EATy t : args' -> case ds of
            _ : ds' ->
                case exprTeleVecLen sig g args' (substExprTele Zero (typeRepl t) ds') rest of
                    Refl -> case lenSubstExprTele Zero (typeRepl t) ds' of
                        Refl -> Refl
    ETVPi _ rest -> case args of
        EATM e : args' -> case ds of
            _ : ds' ->
                case exprTeleVecLen sig g args' (substExprTele Zero (termRepl e) ds') rest of
                    Refl -> case lenSubstExprTele Zero (termRepl e) ds' of
                        Refl -> Refl
    ETVArr _ rest -> case args of
        _ : args' -> case ds of
            _ : ds' ->
                case exprTeleVecLen sig g args' ds' rest of
                    Refl -> Refl
    ETVCo _ rest -> case args of
        EACo co : args' -> case ds of
            _ : ds' ->
                case exprTeleVecLen sig g args' (substExprTele Zero (coerRepl co) ds') rest of
                    Refl -> case lenSubstExprTele Zero (coerRepl co) ds' of
                        Refl -> Refl
    ETVRCo _ rest -> case args of
        EARCo rco : args' -> case ds of
            _ : ds' ->
                case exprTeleVecLen sig g args' (substExprTele Zero (repRepl rco) ds') rest of
                    Refl -> case lenSubstExprTele Zero (repRepl rco) ds' of
                        Refl -> Refl

-- | Lemma C.31 (Unified telescope application): apply @f : Pi Delta. r@ to @args : Delta@.
exprTeleApp ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (ds :: List ExprTeleEntry) (r :: Ty) (args :: List ExprArg) ->
    HasType sig g f (exprTeleTy ds r) ->
    ExprTeleVecOk sig g args ds ->
    HasType sig g (applyExprSpine f args) (applyExprTeleVals ds args r)
exprTeleApp sig g f ds r args hf ok = case ok of
    ETVNil -> hf
    ETVAll ht rest -> case args of
        EATy t : args' -> case ds of
            ETeleAll _ _ _ : ds' ->
                case substExprTeleTy Zero (typeRepl t) ds' r of
                    Refl ->
                        exprTeleApp
                            sig
                            g
                            (ETApp f t)
                            (substExprTele Zero (typeRepl t) ds')
                            (substExprTeleBody Zero (typeRepl t) ds' r)
                            args'
                            (TyTApp hf ht)
                            rest
    ETVPi he rest -> case args of
        EATM e : args' -> case ds of
            ETelePi _ _ _ _ : ds' ->
                case substExprTeleTy Zero (termRepl e) ds' r of
                    Refl ->
                        exprTeleApp
                            sig
                            g
                            (EApp f e)
                            (substExprTele Zero (termRepl e) ds')
                            (substExprTeleBody Zero (termRepl e) ds' r)
                            args'
                            (TyAppR hf he)
                            rest
    ETVArr he rest -> case args of
        EATM e : args' -> case ds of
            ETeleArr _ _ _ _ : ds' ->
                exprTeleApp sig g (EApp f e) ds' r args' (TyApp hf he) rest
    ETVCo hc rest -> case args of
        EACo co : args' -> case ds of
            ETeleCo _ _ : ds' ->
                case substExprTeleTy Zero (coerRepl co) ds' r of
                    Refl ->
                        exprTeleApp
                            sig
                            g
                            (ECoApp f co)
                            (substExprTele Zero (coerRepl co) ds')
                            (substExprTeleBody Zero (coerRepl co) ds' r)
                            args'
                            (TyCoApp hf hc)
                            rest
    ETVRCo hr rest -> case args of
        EARCo rco : args' -> case ds of
            ETeleRCo _ _ : ds' ->
                case substExprTeleTy Zero (repRepl rco) ds' r of
                    Refl ->
                        exprTeleApp
                            sig
                            g
                            (ECoAppR f rco)
                            (substExprTele Zero (repRepl rco) ds')
                            (substExprTeleBody Zero (repRepl rco) ds' r)
                            args'
                            (TyCoAppR hf hr)
                            rest

-- | Split-spine form of Lemma C.31 for @appendExprArgs args0 args1@.
exprTeleAppSplit ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (args0 :: List ExprArg) (ds :: List ExprTeleEntry) (r :: Ty) (args1 :: List ExprArg) ->
    HasType sig g (applyExprSpine f args0) (exprTeleTy ds r) ->
    ExprTeleVecOk sig g args1 ds ->
    HasType sig g (applyExprSpine f (appendExprArgs args0 args1)) (applyExprTeleVals ds args1 r)
exprTeleAppSplit sig g f args0 ds r args1 hf ok =
    case applyExprSpineAppend f args0 args1 of
        Refl -> exprTeleApp sig g (applyExprSpine f args0) ds r args1 hf ok

--------------------------------------------------------------------------------
-- Part 3: Lemma C.30 (Application inversion for mixed expression spines)
--------------------------------------------------------------------------------

-- | One inverted expression-application step from @f : tHead@ to @applyExprArg f a : tOut@.
type AppStep :: Sig -> List Entry -> Expr -> ExprArg -> Ty -> Ty -> Type
data AppStep sig g f a tHead tOut where
    StepTApp ::
        HasKind sig g t k ->
        AppStep sig g f (EATy t) (TAll tm mf k b) (instTy b t)
    StepApp ::
        HasType sig g e a ->
        AppStep sig g f (EATM e) (TArr tm mf mp a b) b
    StepAppR ::
        HasType sig g e a ->
        AppStep sig g f (EATM e) (TPi tm vis mp a b) (instTm b e)
    StepCoApp ::
        CoHas sig g co l rt ->
        AppStep sig g f (EACo co) (TCoArr l rt b) (instCo b co)
    StepCoAppR ::
        RCoHas sig g rco l rt ->
        AppStep sig g f (EARCo rco) (TCoArrR l rt b) (instRCo b rco)

-- | Step-by-step typed application chain from @f : t0@ through @args@ to result @r@.
type AppStepChain :: Sig -> List Entry -> Expr -> List ExprArg -> Ty -> Ty -> Type
data AppStepChain sig g f args t0 r where
    ASCNil :: AppStepChain sig g f [] r r
    ASCCons ::
        AppStep sig g f a t0 tMid ->
        AppStepChain sig g (applyExprArg f a) args tMid r ->
        AppStepChain sig g f (a : args) t0 r

-- | Reconstruct 'HasType' from a prefix typing and an 'AppStepChain'.
appSpineChainApply ::
    HasType sig g f t0 ->
    AppStepChain sig g f args t0 r ->
    HasType sig g (applyExprSpine f args) r
appSpineChainApply hf ASCNil = hf
appSpineChainApply hf (ASCCons (StepTApp ht) rest) = appSpineChainApply (TyTApp hf ht) rest
appSpineChainApply hf (ASCCons (StepApp he) rest) = appSpineChainApply (TyApp hf he) rest
appSpineChainApply hf (ASCCons (StepAppR he) rest) = appSpineChainApply (TyAppR hf he) rest
appSpineChainApply hf (ASCCons (StepCoApp hc) rest) = appSpineChainApply (TyCoApp hf hc) rest
appSpineChainApply hf (ASCCons (StepCoAppR hr) rest) = appSpineChainApply (TyCoAppR hf hr) rest

-- | Unconditional step-by-step inversion result for @applyExprSpine f (appendExprArgs args0 args1)@.
type AppSpineStepsInv :: Sig -> List Entry -> Expr -> List ExprArg -> List ExprArg -> Ty -> Type
data AppSpineStepsInv sig g f args0 args1 r where
    MkAppSpineStepsInv ::
        HasType sig g (applyExprSpine f args0) t0 ->
        AppStepChain sig g (applyExprSpine f args0) args1 t0 r ->
        AppSpineStepsInv sig g f args0 args1 r

-- | Existential prefix-typing witness.
type HasPrefixType :: Sig -> List Entry -> Expr -> Type
data HasPrefixType sig g e where
    MkHasPrefixType :: HasType sig g e t0 -> HasPrefixType sig g e

-- | Known-telescope application inversion result (matching C.41, C.60, and S_KPush).
type AppSpineKnownInv :: Sig -> List Entry -> List ExprArg -> List ExprTeleEntry -> Ty -> Ty -> Type
data AppSpineKnownInv sig g args1 ds r0 r where
    MkAppSpineKnownInv ::
        ExprTeleVecOk sig g args1 ds ->
        r :~: applyExprTeleVals ds args1 r0 ->
        AppSpineKnownInv sig g args1 ds r0 r

-- | Unconditional step-by-step application inversion at empty prefix @args0 = []@.
appSpineInvertStepsBase ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (args1 :: List ExprArg) ->
    HasType sig g (applyExprSpine f args1) r ->
    AppSpineStepsInv sig g f [] args1 r
appSpineInvertStepsBase _ _ _ [] h = MkAppSpineStepsInv h ASCNil
appSpineInvertStepsBase sig g f (a : as) h =
    case appSpineInvertStepsBase sig g (applyExprArg f a) as h of
        MkAppSpineStepsInv hMid chain -> case a of
            EATy _ -> case hMid of
                TyTApp hf ht -> MkAppSpineStepsInv hf (ASCCons (StepTApp ht) chain)
            EATM _ -> case hMid of
                TyApp hf he -> MkAppSpineStepsInv hf (ASCCons (StepApp he) chain)
                TyAppR hf he -> MkAppSpineStepsInv hf (ASCCons (StepAppR he) chain)
            EACo _ -> case hMid of
                TyCoApp hf hc -> MkAppSpineStepsInv hf (ASCCons (StepCoApp hc) chain)
            EARCo _ -> case hMid of
                TyCoAppR hf hr -> MkAppSpineStepsInv hf (ASCCons (StepCoAppR hr) chain)

-- | Lemma C.30 (unconditional step-by-step form) across @appendExprArgs args0 args1@.
appSpineInvertSteps ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (args0 :: List ExprArg) (args1 :: List ExprArg) ->
    HasType sig g (applyExprSpine f (appendExprArgs args0 args1)) r ->
    AppSpineStepsInv sig g f args0 args1 r
appSpineInvertSteps sig g f args0 args1 h =
    case applyExprSpineAppend f args0 args1 of
        Refl -> case appSpineInvertStepsBase sig g (applyExprSpine f args0) args1 h of
            MkAppSpineStepsInv hf chain -> MkAppSpineStepsInv hf chain

-- | Corollary of Lemma C.30: every prefix of a well-typed application spine is well typed.
appSpinePrefixType ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (args0 :: List ExprArg) (args1 :: List ExprArg) ->
    HasType sig g (applyExprSpine f (appendExprArgs args0 args1)) r ->
    HasPrefixType sig g (applyExprSpine f args0)
appSpinePrefixType sig g f args0 args1 h =
    case appSpineInvertSteps sig g f args0 args1 h of
        MkAppSpineStepsInv hf _ -> MkHasPrefixType hf

-- | Upgrade an 'AppStepChain' against a manifest telescope @exprTeleTy ds r0@ of matching length.
appChainToTeleVec ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (args :: List ExprArg) (ds :: List ExprTeleEntry) (r0 :: Ty) ->
    AppStepChain sig g f args (exprTeleTy ds r0) r ->
    lenExprTele ds :~: lenExprArgs args ->
    AppSpineKnownInv sig g args ds r0 r
appChainToTeleVec _ _ _ [] [] _ ASCNil _ = MkAppSpineKnownInv ETVNil Refl
appChainToTeleVec _ _ _ [] (_ : _) _ _ eq = case eq of {}
appChainToTeleVec _ _ _ (_ : _) [] _ _ eq = case eq of {}
appChainToTeleVec sig g f (a : as) (d : ds) r0 (ASCCons step rest) eq =
    case eq of
        Refl -> case d of
            ETeleAll _ _ _ -> case step of
                StepTApp ht -> case a of
                    EATy t ->
                        case substExprTeleTy Zero (typeRepl t) ds r0 of
                            Refl -> case lenSubstExprTele Zero (typeRepl t) ds of
                                Refl ->
                                    case appChainToTeleVec
                                        sig
                                        g
                                        (ETApp f t)
                                        as
                                        (substExprTele Zero (typeRepl t) ds)
                                        (substExprTeleBody Zero (typeRepl t) ds r0)
                                        rest
                                        Refl of
                                        MkAppSpineKnownInv okRest eqR ->
                                            MkAppSpineKnownInv (ETVAll ht okRest) eqR
            ETelePi _ _ _ _ -> case step of
                StepAppR he -> case a of
                    EATM e ->
                        case substExprTeleTy Zero (termRepl e) ds r0 of
                            Refl -> case lenSubstExprTele Zero (termRepl e) ds of
                                Refl ->
                                    case appChainToTeleVec
                                        sig
                                        g
                                        (EApp f e)
                                        as
                                        (substExprTele Zero (termRepl e) ds)
                                        (substExprTeleBody Zero (termRepl e) ds r0)
                                        rest
                                        Refl of
                                        MkAppSpineKnownInv okRest eqR ->
                                            MkAppSpineKnownInv (ETVPi he okRest) eqR
            ETeleArr _ _ _ _ -> case step of
                StepApp he -> case a of
                    EATM e ->
                        case appChainToTeleVec sig g (EApp f e) as ds r0 rest Refl of
                            MkAppSpineKnownInv okRest eqR ->
                                MkAppSpineKnownInv (ETVArr he okRest) eqR
            ETeleCo _ _ -> case step of
                StepCoApp hc -> case a of
                    EACo co ->
                        case substExprTeleTy Zero (coerRepl co) ds r0 of
                            Refl -> case lenSubstExprTele Zero (coerRepl co) ds of
                                Refl ->
                                    case appChainToTeleVec
                                        sig
                                        g
                                        (ECoApp f co)
                                        as
                                        (substExprTele Zero (coerRepl co) ds)
                                        (substExprTeleBody Zero (coerRepl co) ds r0)
                                        rest
                                        Refl of
                                        MkAppSpineKnownInv okRest eqR ->
                                            MkAppSpineKnownInv (ETVCo hc okRest) eqR
            ETeleRCo _ _ -> case step of
                StepCoAppR hr -> case a of
                    EARCo rco ->
                        case substExprTeleTy Zero (repRepl rco) ds r0 of
                            Refl -> case lenSubstExprTele Zero (repRepl rco) ds of
                                Refl ->
                                    case appChainToTeleVec
                                        sig
                                        g
                                        (ECoAppR f rco)
                                        as
                                        (substExprTele Zero (repRepl rco) ds)
                                        (substExprTeleBody Zero (repRepl rco) ds r0)
                                        rest
                                        Refl of
                                        MkAppSpineKnownInv okRest eqR ->
                                            MkAppSpineKnownInv (ETVRCo hr okRest) eqR

{- | Lemma C.30 (known-telescope form): extract 'ExprTeleVecOk' and result equality when
@applyExprSpine f args0@ has manifest telescope type @exprTeleTy ds r0@ of matching length.
-}
appSpineInvertKnown ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (args0 :: List ExprArg) (args1 :: List ExprArg) (ds :: List ExprTeleEntry) (r0 :: Ty) ->
    HasType sig g (applyExprSpine f (appendExprArgs args0 args1)) r ->
    HasType sig g (applyExprSpine f args0) (exprTeleTy ds r0) ->
    lenExprTele ds :~: lenExprArgs args1 ->
    AppSpineKnownInv sig g args1 ds r0 r
appSpineInvertKnown sig g f args0 args1 ds r0 hApp hPrefix lenEq =
    case appSpineInvertSteps sig g f args0 args1 hApp of
        MkAppSpineStepsInv hPrefix' chain ->
            case tyUnique hPrefix' hPrefix of
                Refl -> appChainToTeleVec sig g (applyExprSpine f args0) args1 ds r0 chain lenEq

--------------------------------------------------------------------------------
-- Part 4: Machine-checked counterexample to unrestricted thesis Lemma C.30
--------------------------------------------------------------------------------

-- | Literal unrestricted conclusion of thesis Lemma C.30 (page 226).
type AppSpineUnrestrictedInv :: Sig -> List Entry -> Expr -> List ExprArg -> List ExprArg -> Ty -> Type
data AppSpineUnrestrictedInv sig g f args0 args1 r where
    MkAppSpineUnrestrictedInv ::
        forall sig g f args0 args1 r r0.
        foreach (ds :: List ExprTeleEntry) ->
        HasType sig g (applyExprSpine f args0) (exprTeleTy ds r0) ->
        ExprTeleVecOk sig g args1 ds ->
        r :~: applyExprTeleVals ds args1 r0 ->
        AppSpineUnrestrictedInv sig g f args0 args1 r

-- | Well-formed context binding @f : forall (a : Type). a@ (thesis page 92).
c30Ctx :: List Entry
c30Ctx = [ETerm (TAll ModeP (TTm (EMatch Unmatchable)) KType (TVar Zero))]

-- | Head expression @f@ (index 0 in 'c30Ctx').
c30Head :: Expr
c30Head = EVar Zero

-- | Function type @Matchability -> Matchability@ instantiating @a@.
c30ArgTy :: Ty
c30ArgTy = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability

-- | Two-argument spine @[EATy (Matchability -> Matchability), EATM Matchable]@.
c30Args :: List ExprArg
c30Args = [EATy c30ArgTy, EATM (EMatch Matchable)]

-- | 'c30Ctx' is well formed in the empty signature.
c30CtxWf :: WfCtx [] c30Ctx
c30CtxWf =
    ExtendCtx
        (TermEntry (LiftedResult (KAll (KTm TyMatch Refl) WfKType (KVarT EHere))))
        EmptyCtx

-- | @f : forall (a : Type). a@ in 'c30Ctx'.
c30HeadTyped :: HasType [] c30Ctx c30Head (TAll ModeP (TTm (EMatch Unmatchable)) KType (TVar Zero))
c30HeadTyped = TyVar EHere

-- | @(f {Matchability -> Matchability}) Matchable : Matchability@ is well typed in 'c30Ctx'.
c30AppTyped :: HasType [] c30Ctx (applyExprSpine c30Head c30Args) TMatchability
c30AppTyped =
    TyApp
        (TyTApp c30HeadTyped (KArr (KTm TyMatch Refl) KMultMany KMatchability KMatchability))
        TyMatch

-- | Machine-checked disproof of the unrestricted wording of thesis Lemma C.30.
c30UnrestrictedFalse :: AppSpineUnrestrictedInv [] c30Ctx c30Head [] c30Args TMatchability -> Absurd
c30UnrestrictedFalse (MkAppSpineUnrestrictedInv ds hf ok _) =
    case ds of
        [] -> case ok of {}
        d1 : ds1 -> case d1 of
            ETeleAll _ _ _ -> case ds1 of
                [] -> case ok of
                    ETVAll _ ok2 -> case ok2 of {}
                d2 : _ -> case d2 of
                    ETeleAll _ _ _ -> case tyUnique c30HeadTyped hf of {}
                    ETelePi _ _ _ _ -> case tyUnique c30HeadTyped hf of {}
                    ETeleArr _ _ _ _ -> case tyUnique c30HeadTyped hf of {}
                    ETeleCo _ _ -> case tyUnique c30HeadTyped hf of {}
                    ETeleRCo _ _ -> case tyUnique c30HeadTyped hf of {}
            ETelePi _ _ _ _ -> case ok of {}
            ETeleArr _ _ _ _ -> case ok of {}
            ETeleCo _ _ -> case ok of {}
            ETeleRCo _ _ -> case ok of {}
