{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Telescope metatheory for the second kernel (Eisenberg's thesis, Appendix C):

  * Lemma C.39 ('idTelescopeKArgs', 'idTelescopeKArgsIn'): identity telescopes
    @dom(Delta) : Delta@, together with kinding corollaries for datatype,
    newtype, and type-family applications;
  * Lemma C.32 ('teleInstCo', 'kargsInstCo'): iterated coercion instantiation
    @eta \@ gamma_bar@ over heterogeneous quantifier telescopes (@TAll@, @TPi@,
    and @TCoArr@);
  * Lemmas C.24, C.25, and C.26 ('teleVecAppend', 'teleVecSnocAll',
    'teleVecSnocPi', 'teleVecSnocCo'): right-extension and concatenation of
    heterogeneous telescope argument vectors.

See Note [Identity telescopes and heterogeneous instantiation].
-}
module DHCore.Dep.AppendixC.Telescopes (
    -- * Parameter-telescope helpers and Lemma C.39 (Identity telescopes)
    lenKinds (..),
    domVars (..),
    appendCtx (..),
    wfKindsToWfCtx (..),
    lookupParamCtxAcc (..),
    lookupParamCtxAt (..),
    idTelescopeKArgsAcc (..),
    idTelescopeKArgsIn (..),
    idTelescopeKArgs (..),
    idDeclAppKind (..),
    idNewDeclAppKind (..),
    idFamilyAppKind (..),

    -- * Heterogeneous quantifier telescopes and Lemmas C.24–C.26
    TeleEntry (..),
    TeleVal (..),
    teleValRepl (..),
    wrapTeleEntry (..),
    teleTy (..),
    unitBody (..),
    appendTele (..),
    appendTeleVals (..),
    substTeleEntry (..),
    substTele (..),
    substTeleBody (..),
    substTeleKind (..),
    substTeleTail (..),
    substTeleTy (..),
    substTeleAppend (..),
    applyTeleVals (..),
    applyTeleKind (..),
    applyTeleTail (..),
    TeleVecOk (..),
    teleVecAppend (..),
    teleVecSnocAll (..),
    teleVecSnocPi (..),
    teleVecSnocCo (..),

    -- * Lemma C.32 (Telescope coercion instantiation)
    TeleCoArg (..),
    instTeleCoStep (..),
    instTeleCo (..),
    appendTeleCoArgs (..),
    reflTeleCoArg (..),
    reflTeleCoArgs (..),
    TeleCoVecOk (..),
    teleCoVecLeft (..),
    teleCoVecRight (..),
    teleCoVecRefl (..),
    teleCoVecAppend (..),
    teleInstCo (..),

    -- * Bridge from KArgs to heterogeneous telescopes
    kindsToTeleEnvD (..),
    kindsToTele (..),
    tyVals (..),
    coArgsToTeleCoArgs (..),
    kargsToTeleVec (..),
    kargsCoToTeleCoVec (..),
    kargsInstCo (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AppendixC.SubcontextLookup (shiftEntryN (..), shiftEntryNType, shiftKindN (..))
import DHCore.Dep.AppendixC.Telescopes.IdSubst (idEnv (..), substParamsIdShiftK)
import DHCore.Dep.Lemmas (shiftSubstTy, substShiftTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Meta (kArgsToKind, kindedCanon)
import DHCore.Dep.Params (
    addNatSuccR,
    addNatZeroR,
    shiftArgCoAt,
    shiftCohRepl,
    shiftSubstArgs,
    shiftUR,
    substParamsInstDK,
    substShiftArgs,
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    Repl (..),
    RetVis,
    TermMode (..),
    Ty (..),
    addNat (..),
    argAt (..),
    argCo (..),
    coerRepl (..),
    cohRepl (..),
    instCo (..),
    instTy (..),
    reflect (..),
    shiftArgs (..),
    shiftE (..),
    shiftKind (..),
    shiftRepl (..),
    shiftTy (..),
    substArgs (..),
    substKind (..),
    substParamsKind (..),
    substParamsKindD (..),
    substTy (..),
    tConApp (..),
    tyArgs (..),
    typeRepl (..),
    unitBody (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (
    CoArgs (..),
    CoHas (..),
    Decl (..),
    Entry (..),
    HasKind (..),
    KArgs (..),
    Lookup (..),
    LookupEntry (..),
    Sig,
    WfDecls (..),
    WfKinds (..),
    WfNew (..),
    WfSig,
    lenCtx (..),
    paramCtx (..),
    paramCtxAcc (..),
    shiftEntry (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Identity telescopes and heterogeneous instantiation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Eisenberg's thesis (Appendix C):

  * Lemma C.39 ("Identity telescopes", page 239) states that for any
    well-formed telescope @Delta@, the vector @dom(Delta)@ checks against
    @Delta@ in @G, Delta@. In our kernel, declaration parameter telescopes
    are lists of kinds @ks@ checked by 'WfKinds' and checked against
    argument vectors by 'KArgs'. 'idTelescopeKArgsIn' proves that
    @domVars (lenKinds ks)@ satisfies 'KArgs' in @paramCtxAcc base ks@ for
    any ambient context @base@, using 'substParamsIdShiftK' on finitely
    scoped kinds.

  * Lemma C.32 ("Instantiating a coercion with a vector of coercions",
    page 235) iterates coercion instantiation over a quantifier telescope
    @Pi Delta. tau@. 'TeleEntry' models heterogeneous telescopes mixing
    'TAll', 'TPi', and 'TCoArr' binders, and 'teleInstCo' instantiates a
    nominal coercion with a 'TeleCoVecOk' vector via 'CInst', 'CInstR', and
    'CCoInst'.

  * Lemmas C.24, C.25, and C.26 (pages 232–233) construct and decompose
    vectors from the right (snoc). 'teleVecAppend', 'teleVecSnocAll',
    'teleVecSnocPi', and 'teleVecSnocCo' prove arbitrary right-extension
    for heterogeneous vectors over 'TeleEntry'.
-}

--------------------------------------------------------------------------------
-- Part 1: Lemma C.39 (Identity telescopes)
--------------------------------------------------------------------------------

-- | Number of kinds in a parameter telescope.
lenKinds :: List Kind -> Nat
lenKinds [] = Zero
lenKinds (_ : ks) = Succ (lenKinds ks)

-- | Identity variable vector in source order: @[TVar (n-1), ..., TVar 0]@.
domVars :: Nat -> List Ty
domVars Zero = []
domVars (Succ n) = TVar n : domVars n

-- | Append two context prefixes (most-recent entry first).
appendCtx :: List Entry -> List Entry -> List Entry
appendCtx [] base = base
appendCtx (en : ps) base = en : appendCtx ps base

-- | Extend a well-formed context with a well-formed parameter telescope.
wfKindsToWfCtx :: WfCtx sig ps -> WfKinds sig ps ks -> WfCtx sig (paramCtxAcc ps ks)
wfKindsToWfCtx wg WfKindsNil = wg
wfKindsToWfCtx wg (WfKindsCons wk _ rest) = wfKindsToWfCtx (ExtendCtx (TypeEntry wk) wg) rest

-- | Commute one shift across 'shiftEntryN'.
shiftEntryNSuccR ::
    foreach (n :: Nat) (en :: Entry) ->
    shiftEntryN n (shiftEntry Zero en) :~: shiftEntry Zero (shiftEntryN n en)
shiftEntryNSuccR Zero _ = Refl
shiftEntryNSuccR (Succ n) en = case shiftEntryNSuccR n en of
    Refl -> Refl

-- | Weaken a 'LookupEntry' under all binders added by 'paramCtxAcc'.
lookupParamCtxAcc ::
    foreach (g :: List Entry) (ks :: List Kind) (x :: Nat) (en :: Entry) ->
    LookupEntry g x en ->
    LookupEntry (paramCtxAcc g ks) (addNat (lenKinds ks) x) (shiftEntryN (lenKinds ks) en)
lookupParamCtxAcc _ [] _ _ l = l
lookupParamCtxAcc g (k : ks) x en l =
    case lookupParamCtxAcc (EType k : g) ks (Succ x) (shiftEntry Zero en) (EThere l) of
        l' -> case addNatSuccR (lenKinds ks) x of
            Refl -> case shiftEntryNSuccR (lenKinds ks) en of
                Refl -> l'

-- | Look up the parameter @k@ in @paramCtxAcc (EType k : g) ks@.
lookupParamCtxAt ::
    foreach (g :: List Entry) (ks :: List Kind) (k :: Kind) ->
    LookupEntry (paramCtxAcc (EType k : g) ks) (lenKinds ks) (EType (shiftKindN (Succ (lenKinds ks)) k))
lookupParamCtxAt g ks k =
    case lookupParamCtxAcc (EType k : g) ks Zero (shiftEntry Zero (EType k)) EHere of
        l -> case addNatZeroR (lenKinds ks) of
            Refl -> case shiftEntryNSuccR (lenKinds ks) (EType k) of
                Refl -> case shiftEntryNType (Succ (lenKinds ks)) k of
                    Refl -> l

-- | Accumulator form of Lemma C.39: @dom(ks) : ks@ in @paramCtxAcc (appendCtx ps base) ks@.
idTelescopeKArgsAcc ::
    foreach (sig :: Sig) (base :: List Entry) (ps :: List Entry) (ks :: List Kind) ->
    WfKinds sig ps ks ->
    KArgs sig (paramCtxAcc (appendCtx ps base) ks) (domVars (lenKinds ks)) ks (idEnv (lenKinds ks) (lenCtx ps))
idTelescopeKArgsAcc _ _ _ [] WfKindsNil = KArgsNil
idTelescopeKArgsAcc sig base ps (k : ks) (WfKindsCons _ scK restWf) =
    case substParamsIdShiftK (Succ (lenKinds ks)) (lenCtx ps) k scK of
        Refl ->
            KArgsCons
                (KVarT (lookupParamCtxAt (appendCtx ps base) ks k))
                (idTelescopeKArgsAcc sig base (EType k : ps) ks restWf)

-- | Lemma C.39 in any ambient context @base@: @dom(ks) : ks@ in @paramCtxAcc base ks@.
idTelescopeKArgsIn ::
    foreach (sig :: Sig) (base :: List Entry) (ks :: List Kind) ->
    WfKinds sig [] ks ->
    KArgs sig (paramCtxAcc base ks) (domVars (lenKinds ks)) ks []
idTelescopeKArgsIn sig base ks = idTelescopeKArgsAcc sig base [] ks

-- | Lemma C.39 (Identity telescopes): @dom(ks) : ks@ in @paramCtx ks@.
idTelescopeKArgs ::
    foreach (sig :: Sig) (ks :: List Kind) ->
    WfKinds sig [] ks ->
    KArgs sig (paramCtx ks) (domVars (lenKinds ks)) ks []
idTelescopeKArgs sig ks = idTelescopeKArgsIn sig [] ks

-- | Extract the parameter-kind well-formedness of a datatype declaration from 'WfSig'.
wfKindsAtDecl :: WfDecls sig ds -> Lookup ds d (MkDecl ks cs) -> WfKinds sig [] ks
wfKindsAtDecl WfDeclsNil l = case l of {}
wfKindsAtDecl (WfDeclsCons wk _ _) LHere = wk
wfKindsAtDecl (WfDeclsCons _ _ wd) (LThere l) = wfKindsAtDecl wd l
wfKindsAtDecl (WfDeclsCoCons _ _ wd) (LThere l) = wfKindsAtDecl wd l
wfKindsAtDecl (WfDeclsNew _ wd) (LThere l) = wfKindsAtDecl wd l
wfKindsAtDecl (WfDeclsFamily _ _ _ wd) (LThere l) = wfKindsAtDecl wd l

-- | Extract the parameter-kind well-formedness of a newtype declaration from 'WfSig'.
wfKindsAtNew :: WfDecls sig ds -> Lookup ds d (MkNewDecl ks rep) -> WfKinds sig [] ks
wfKindsAtNew WfDeclsNil l = case l of {}
wfKindsAtNew (WfDeclsNew (WfNew wk _ _) _) LHere = wk
wfKindsAtNew (WfDeclsCons _ _ wd) (LThere l) = wfKindsAtNew wd l
wfKindsAtNew (WfDeclsCoCons _ _ wd) (LThere l) = wfKindsAtNew wd l
wfKindsAtNew (WfDeclsNew _ wd) (LThere l) = wfKindsAtNew wd l
wfKindsAtNew (WfDeclsFamily _ _ _ wd) (LThere l) = wfKindsAtNew wd l

-- | Extract the parameter-kind well-formedness of a type family declaration from 'WfSig'.
wfKindsAtFamily :: WfDecls sig ds -> Lookup ds f (MkFamilyDecl ks mode rules) -> WfKinds sig [] ks
wfKindsAtFamily WfDeclsNil l = case l of {}
wfKindsAtFamily (WfDeclsFamily wk _ _ _) LHere = wk
wfKindsAtFamily (WfDeclsCons _ _ wd) (LThere l) = wfKindsAtFamily wd l
wfKindsAtFamily (WfDeclsCoCons _ _ wd) (LThere l) = wfKindsAtFamily wd l
wfKindsAtFamily (WfDeclsNew _ wd) (LThere l) = wfKindsAtFamily wd l
wfKindsAtFamily (WfDeclsFamily _ _ _ wd) (LThere l) = wfKindsAtFamily wd l

-- | Corollary of C.39: an algebraic datatype applied to @dom(ks)@ has kind 'KType'.
idDeclAppKind ::
    foreach (sig :: Sig) (base :: List Entry) (d :: Nat) (ks :: List Kind) ->
    WfSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    HasKind sig (paramCtxAcc base ks) (tConApp d (domVars (lenKinds ks))) KType
idDeclAppKind sig base d ks ws ld =
    kArgsToKind d (domVars (lenKinds ks)) ks Refl ld (idTelescopeKArgsIn sig base ks (wfKindsAtDecl ws ld))

-- | Corollary of C.39: a newtype applied to @dom(ks)@ has kind 'KType'.
idNewDeclAppKind ::
    foreach (sig :: Sig) (base :: List Entry) (d :: Nat) (ks :: List Kind) ->
    WfSig sig ->
    Lookup sig d (MkNewDecl ks rep) ->
    HasKind sig (paramCtxAcc base ks) (tConApp d (domVars (lenKinds ks))) KType
idNewDeclAppKind sig base d ks ws ld =
    kArgsToKind d (domVars (lenKinds ks)) ks Refl ld (idTelescopeKArgsIn sig base ks (wfKindsAtNew ws ld))

-- | Corollary of C.39: a type family applied to @dom(ks)@ has kind 'KType'.
idFamilyAppKind ::
    foreach (sig :: Sig) (base :: List Entry) (f :: Nat) (ks :: List Kind) ->
    WfSig sig ->
    Lookup sig f (MkFamilyDecl ks mode rules) ->
    HasKind sig (paramCtxAcc base ks) (TFam f (domVars (lenKinds ks))) KType
idFamilyAppKind sig base f ks ws lf =
    KFamily lf (idTelescopeKArgsIn sig base ks (wfKindsAtFamily ws lf))

--------------------------------------------------------------------------------
-- Part 2: Heterogeneous quantifier telescopes and Lemmas C.24–C.26
--------------------------------------------------------------------------------

-- | One binder in a heterogeneous quantifier telescope.
data TeleEntry
    = TeleAll TermMode Ty Kind
    | TelePi TermMode RetVis Ty Ty
    | TeleCo Ty Ty
    deriving (Eq, Show)

-- | One argument in a heterogeneous vector matching a telescope.
data TeleVal
    = TVTy Ty
    | TVCo Co
    deriving (Eq, Show)

-- | Substitution replacement carried by one heterogeneous telescope value.
teleValRepl :: TeleVal -> Repl
teleValRepl (TVTy t) = typeRepl t
teleValRepl (TVCo co) = coerRepl co

-- | Wrap a result type in a single telescope binder.
wrapTeleEntry :: TeleEntry -> Ty -> Ty
wrapTeleEntry (TeleAll tm mf k) r = TAll tm mf k r
wrapTeleEntry (TelePi tm vis mp a) r = TPi tm vis mp a r
wrapTeleEntry (TeleCo l rt) r = TCoArr l rt r

-- | Wrap a result type in a telescope of binders (outermost binder first).
teleTy :: List TeleEntry -> Ty -> Ty
teleTy [] r = r
teleTy (d : ds) r = wrapTeleEntry d (teleTy ds r)

-- | Concatenate two quantifier telescopes.
appendTele :: List TeleEntry -> List TeleEntry -> List TeleEntry
appendTele [] ds2 = ds2
appendTele (d : ds1) ds2 = d : appendTele ds1 ds2

-- | Concatenate two heterogeneous argument vectors.
appendTeleVals :: List TeleVal -> List TeleVal -> List TeleVal
appendTeleVals [] vs2 = vs2
appendTeleVals (v : vs1) vs2 = v : appendTeleVals vs1 vs2

-- | Substitute at position @c@ into a single telescope binder.
substTeleEntry :: Nat -> Repl -> TeleEntry -> TeleEntry
substTeleEntry c s (TeleAll tm mf k) = TeleAll tm (substTy c s mf) (substKind c s k)
substTeleEntry c s (TelePi tm vis mp a) = TelePi tm vis (substTy c s mp) (substTy c s a)
substTeleEntry c s (TeleCo l rt) = TeleCo (substTy c s l) (substTy c s rt)

-- | Substitute at position @c@ into a quantifier telescope.
substTele :: Nat -> Repl -> List TeleEntry -> List TeleEntry
substTele _ _ [] = []
substTele c s (d : ds) = substTeleEntry c s d : substTele (Succ c) (shiftRepl Zero s) ds

-- | Substitute at position @c@ into a type sitting under telescope @ds@.
substTeleBody :: Nat -> Repl -> List TeleEntry -> Ty -> Ty
substTeleBody c s [] r = substTy c s r
substTeleBody c s (_ : ds) r = substTeleBody (Succ c) (shiftRepl Zero s) ds r

-- | Substitute at position @c@ into a kind sitting under telescope @ds@.
substTeleKind :: Nat -> Repl -> List TeleEntry -> Kind -> Kind
substTeleKind c s [] k = substKind c s k
substTeleKind c s (_ : ds) k = substTeleKind (Succ c) (shiftRepl Zero s) ds k

-- | Substitute at position @c@ into a suffix telescope @ds2@ sitting under @ds1@.
substTeleTail :: Nat -> Repl -> List TeleEntry -> List TeleEntry -> List TeleEntry
substTeleTail c s [] ds2 = substTele c s ds2
substTeleTail c s (_ : ds1) ds2 = substTeleTail (Succ c) (shiftRepl Zero s) ds1 ds2

-- | Commute 'substTy' with 'wrapTeleEntry'.
substWrapTeleEntry ::
    foreach (c :: Nat) (s :: Repl) (d :: TeleEntry) (r :: Ty) ->
    substTy c s (wrapTeleEntry d r) :~: wrapTeleEntry (substTeleEntry c s d) (substTy (Succ c) (shiftRepl Zero s) r)
substWrapTeleEntry _ _ (TeleAll _ _ _) _ = Refl
substWrapTeleEntry _ _ (TelePi _ _ _ _) _ = Refl
substWrapTeleEntry _ _ (TeleCo _ _) _ = Refl

-- | Commute 'substTy' with 'teleTy'.
substTeleTy ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (r :: Ty) ->
    substTy c s (teleTy ds r) :~: teleTy (substTele c s ds) (substTeleBody c s ds r)
substTeleTy _ _ [] _ = Refl
substTeleTy c s (d : ds) r =
    case substWrapTeleEntry c s d (teleTy ds r) of
        Refl -> case substTeleTy (Succ c) (shiftRepl Zero s) ds r of
            Refl -> Refl

-- | Commute 'substTele' with 'appendTele'.
substTeleAppend ::
    foreach (c :: Nat) (s :: Repl) (ds1 :: List TeleEntry) (ds2 :: List TeleEntry) ->
    substTele c s (appendTele ds1 ds2) :~: appendTele (substTele c s ds1) (substTeleTail c s ds1 ds2)
substTeleAppend _ _ [] _ = Refl
substTeleAppend c s (_ : ds1) ds2 = case substTeleAppend (Succ c) (shiftRepl Zero s) ds1 ds2 of
    Refl -> Refl

-- | Instantiate a result type @r@ under telescope @ds@ with vector @vs@.
applyTeleVals :: List TeleEntry -> List TeleVal -> Ty -> Ty
applyTeleVals [] _ r = r
applyTeleVals (_ : _) [] r = r
applyTeleVals (_ : ds) (v : vs) r =
    applyTeleVals (substTele Zero (teleValRepl v) ds) vs (substTeleBody Zero (teleValRepl v) ds r)

-- | Instantiate a kind @k@ under telescope @ds@ with vector @vs@.
applyTeleKind :: List TeleEntry -> List TeleVal -> Kind -> Kind
applyTeleKind [] _ k = k
applyTeleKind (_ : _) [] k = k
applyTeleKind (_ : ds) (v : vs) k =
    applyTeleKind (substTele Zero (teleValRepl v) ds) vs (substTeleKind Zero (teleValRepl v) ds k)

-- | Instantiate a suffix telescope @ds2@ under prefix @ds1@ with vector @vs1@.
applyTeleTail :: List TeleEntry -> List TeleVal -> List TeleEntry -> List TeleEntry
applyTeleTail [] _ ds2 = ds2
applyTeleTail (_ : _) [] ds2 = ds2
applyTeleTail (_ : ds1) (v : vs1) ds2 =
    applyTeleTail (substTele Zero (teleValRepl v) ds1) vs1 (substTeleTail Zero (teleValRepl v) ds1 ds2)

-- | @TeleVecOk sig g vs ds@: heterogeneous argument vector @vs@ checks against telescope @ds@.
type TeleVecOk :: Sig -> List Entry -> List TeleVal -> List TeleEntry -> Type
data TeleVecOk sig g vs ds where
    TVNil :: TeleVecOk sig g [] []
    TVAll ::
        HasKind sig g t k ->
        TeleVecOk sig g vs (substTele Zero (typeRepl t) ds) ->
        TeleVecOk sig g (TVTy t : vs) (TeleAll tm mf k : ds)
    TVPi ::
        HasKind sig g t (KTy a) ->
        TeleVecOk sig g vs (substTele Zero (typeRepl t) ds) ->
        TeleVecOk sig g (TVTy t : vs) (TelePi tm vis mp a : ds)
    TVCoer ::
        CoHas sig g co l rt ->
        TeleVecOk sig g vs (substTele Zero (coerRepl co) ds) ->
        TeleVecOk sig g (TVCo co : vs) (TeleCo l rt : ds)

-- | Concatenate two typed telescope argument vectors (generalizes Lemmas C.24–C.26).
teleVecAppend ::
    foreach (sig :: Sig) (g :: List Entry) (vs1 :: List TeleVal) (ds1 :: List TeleEntry) (vs2 :: List TeleVal) (ds2 :: List TeleEntry) ->
    TeleVecOk sig g vs1 ds1 ->
    TeleVecOk sig g vs2 (applyTeleTail ds1 vs1 ds2) ->
    TeleVecOk sig g (appendTeleVals vs1 vs2) (appendTele ds1 ds2)
teleVecAppend sig g vs1 ds1 vs2 ds2 ok1 ok2 = case ok1 of
    TVNil -> ok2
    TVAll ht rest1 -> case vs1 of
        TVTy t : vs1' -> case ds1 of
            TeleAll _ _ _ : ds1' -> case substTeleAppend Zero (typeRepl t) ds1' ds2 of
                Refl ->
                    TVAll
                        ht
                        ( teleVecAppend
                            sig
                            g
                            vs1'
                            (substTele Zero (typeRepl t) ds1')
                            vs2
                            (substTeleTail Zero (typeRepl t) ds1' ds2)
                            rest1
                            ok2
                        )
    TVPi ht rest1 -> case vs1 of
        TVTy t : vs1' -> case ds1 of
            TelePi _ _ _ _ : ds1' -> case substTeleAppend Zero (typeRepl t) ds1' ds2 of
                Refl ->
                    TVPi
                        ht
                        ( teleVecAppend
                            sig
                            g
                            vs1'
                            (substTele Zero (typeRepl t) ds1')
                            vs2
                            (substTeleTail Zero (typeRepl t) ds1' ds2)
                            rest1
                            ok2
                        )
    TVCoer hc rest1 -> case vs1 of
        TVCo co : vs1' -> case ds1 of
            TeleCo _ _ : ds1' -> case substTeleAppend Zero (coerRepl co) ds1' ds2 of
                Refl ->
                    TVCoer
                        hc
                        ( teleVecAppend
                            sig
                            g
                            vs1'
                            (substTele Zero (coerRepl co) ds1')
                            vs2
                            (substTeleTail Zero (coerRepl co) ds1' ds2)
                            rest1
                            ok2
                        )

-- | 'substTeleTail' on a singleton 'TeleAll' binder.
substTeleTailAll ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (tm :: TermMode) (mf :: Ty) (k :: Kind) ->
    substTeleTail c s ds [TeleAll tm mf k] :~: [TeleAll tm (substTeleBody c s ds mf) (substTeleKind c s ds k)]
substTeleTailAll _ _ [] _ _ _ = Refl
substTeleTailAll c s (_ : ds) tm mf k = substTeleTailAll (Succ c) (shiftRepl Zero s) ds tm mf k

-- | 'substTeleTail' on a singleton 'TelePi' binder.
substTeleTailPi ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) ->
    substTeleTail c s ds [TelePi tm vis mp a] :~: [TelePi tm vis (substTeleBody c s ds mp) (substTeleBody c s ds a)]
substTeleTailPi _ _ [] _ _ _ _ = Refl
substTeleTailPi c s (_ : ds) tm vis mp a = substTeleTailPi (Succ c) (shiftRepl Zero s) ds tm vis mp a

-- | 'substTeleTail' on a singleton 'TeleCo' binder.
substTeleTailCo ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (l :: Ty) (rt :: Ty) ->
    substTeleTail c s ds [TeleCo l rt] :~: [TeleCo (substTeleBody c s ds l) (substTeleBody c s ds rt)]
substTeleTailCo _ _ [] _ _ = Refl
substTeleTailCo c s (_ : ds) l rt = substTeleTailCo (Succ c) (shiftRepl Zero s) ds l rt

-- | 'applyTeleTail' on a singleton 'TeleAll' binder.
applyTeleTailAll ::
    foreach (ds :: List TeleEntry) (vs :: List TeleVal) (tm :: TermMode) (mf :: Ty) (k :: Kind) ->
    TeleVecOk sig g vs ds ->
    applyTeleTail ds vs [TeleAll tm mf k] :~: [TeleAll tm (applyTeleVals ds vs mf) (applyTeleKind ds vs k)]
applyTeleTailAll ds vs tm mf k ok = case ok of
    TVNil -> Refl
    TVAll _ rest -> case ds of
        _ : ds' -> case vs of
            TVTy t : vs' -> case substTeleTailAll Zero (typeRepl t) ds' tm mf k of
                Refl ->
                    applyTeleTailAll
                        (substTele Zero (typeRepl t) ds')
                        vs'
                        tm
                        (substTeleBody Zero (typeRepl t) ds' mf)
                        (substTeleKind Zero (typeRepl t) ds' k)
                        rest
    TVPi _ rest -> case ds of
        _ : ds' -> case vs of
            TVTy t : vs' -> case substTeleTailAll Zero (typeRepl t) ds' tm mf k of
                Refl ->
                    applyTeleTailAll
                        (substTele Zero (typeRepl t) ds')
                        vs'
                        tm
                        (substTeleBody Zero (typeRepl t) ds' mf)
                        (substTeleKind Zero (typeRepl t) ds' k)
                        rest
    TVCoer _ rest -> case ds of
        _ : ds' -> case vs of
            TVCo co : vs' -> case substTeleTailAll Zero (coerRepl co) ds' tm mf k of
                Refl ->
                    applyTeleTailAll
                        (substTele Zero (coerRepl co) ds')
                        vs'
                        tm
                        (substTeleBody Zero (coerRepl co) ds' mf)
                        (substTeleKind Zero (coerRepl co) ds' k)
                        rest

-- | 'applyTeleTail' on a singleton 'TelePi' binder.
applyTeleTailPi ::
    foreach (ds :: List TeleEntry) (vs :: List TeleVal) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) ->
    TeleVecOk sig g vs ds ->
    applyTeleTail ds vs [TelePi tm vis mp a] :~: [TelePi tm vis (applyTeleVals ds vs mp) (applyTeleVals ds vs a)]
applyTeleTailPi ds vs tm vis mp a ok = case ok of
    TVNil -> Refl
    TVAll _ rest -> case ds of
        _ : ds' -> case vs of
            TVTy t : vs' -> case substTeleTailPi Zero (typeRepl t) ds' tm vis mp a of
                Refl ->
                    applyTeleTailPi
                        (substTele Zero (typeRepl t) ds')
                        vs'
                        tm
                        vis
                        (substTeleBody Zero (typeRepl t) ds' mp)
                        (substTeleBody Zero (typeRepl t) ds' a)
                        rest
    TVPi _ rest -> case ds of
        _ : ds' -> case vs of
            TVTy t : vs' -> case substTeleTailPi Zero (typeRepl t) ds' tm vis mp a of
                Refl ->
                    applyTeleTailPi
                        (substTele Zero (typeRepl t) ds')
                        vs'
                        tm
                        vis
                        (substTeleBody Zero (typeRepl t) ds' mp)
                        (substTeleBody Zero (typeRepl t) ds' a)
                        rest
    TVCoer _ rest -> case ds of
        _ : ds' -> case vs of
            TVCo co : vs' -> case substTeleTailPi Zero (coerRepl co) ds' tm vis mp a of
                Refl ->
                    applyTeleTailPi
                        (substTele Zero (coerRepl co) ds')
                        vs'
                        tm
                        vis
                        (substTeleBody Zero (coerRepl co) ds' mp)
                        (substTeleBody Zero (coerRepl co) ds' a)
                        rest

-- | 'applyTeleTail' on a singleton 'TeleCo' binder.
applyTeleTailCo ::
    foreach (ds :: List TeleEntry) (vs :: List TeleVal) (l :: Ty) (rt :: Ty) ->
    TeleVecOk sig g vs ds ->
    applyTeleTail ds vs [TeleCo l rt] :~: [TeleCo (applyTeleVals ds vs l) (applyTeleVals ds vs rt)]
applyTeleTailCo ds vs l rt ok = case ok of
    TVNil -> Refl
    TVAll _ rest -> case ds of
        _ : ds' -> case vs of
            TVTy t : vs' -> case substTeleTailCo Zero (typeRepl t) ds' l rt of
                Refl ->
                    applyTeleTailCo
                        (substTele Zero (typeRepl t) ds')
                        vs'
                        (substTeleBody Zero (typeRepl t) ds' l)
                        (substTeleBody Zero (typeRepl t) ds' rt)
                        rest
    TVPi _ rest -> case ds of
        _ : ds' -> case vs of
            TVTy t : vs' -> case substTeleTailCo Zero (typeRepl t) ds' l rt of
                Refl ->
                    applyTeleTailCo
                        (substTele Zero (typeRepl t) ds')
                        vs'
                        (substTeleBody Zero (typeRepl t) ds' l)
                        (substTeleBody Zero (typeRepl t) ds' rt)
                        rest
    TVCoer _ rest -> case ds of
        _ : ds' -> case vs of
            TVCo co : vs' -> case substTeleTailCo Zero (coerRepl co) ds' l rt of
                Refl ->
                    applyTeleTailCo
                        (substTele Zero (coerRepl co) ds')
                        vs'
                        (substTeleBody Zero (coerRepl co) ds' l)
                        (substTeleBody Zero (coerRepl co) ds' rt)
                        rest

-- | Lemma C.24 (snoc for an irrelevant type binder): append a 'TeleAll' argument on the right.
teleVecSnocAll ::
    foreach (sig :: Sig) (g :: List Entry) (vs :: List TeleVal) (ds :: List TeleEntry) (tm :: TermMode) (mf :: Ty) (k :: Kind) (t :: Ty) ->
    TeleVecOk sig g vs ds ->
    HasKind sig g t (applyTeleKind ds vs k) ->
    TeleVecOk sig g (appendTeleVals vs [TVTy t]) (appendTele ds [TeleAll tm mf k])
teleVecSnocAll sig g vs ds tm mf k t ok ht =
    case applyTeleTailAll ds vs tm mf k ok of
        Refl -> teleVecAppend sig g vs ds [TVTy t] [TeleAll tm mf k] ok (TVAll ht TVNil)

-- | Lemma C.25 (snoc for a retained binder): append a 'TelePi' argument on the right.
teleVecSnocPi ::
    foreach (sig :: Sig) (g :: List Entry) (vs :: List TeleVal) (ds :: List TeleEntry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (t :: Ty) ->
    TeleVecOk sig g vs ds ->
    HasKind sig g t (KTy (applyTeleVals ds vs a)) ->
    TeleVecOk sig g (appendTeleVals vs [TVTy t]) (appendTele ds [TelePi tm vis mp a])
teleVecSnocPi sig g vs ds tm vis mp a t ok ht =
    case applyTeleTailPi ds vs tm vis mp a ok of
        Refl -> teleVecAppend sig g vs ds [TVTy t] [TelePi tm vis mp a] ok (TVPi ht TVNil)

-- | Lemma C.26 (snoc for a coercion binder): append a 'TeleCo' argument on the right.
teleVecSnocCo ::
    foreach (sig :: Sig) (g :: List Entry) (vs :: List TeleVal) (ds :: List TeleEntry) (l :: Ty) (rt :: Ty) (co :: Co) ->
    TeleVecOk sig g vs ds ->
    CoHas sig g co (applyTeleVals ds vs l) (applyTeleVals ds vs rt) ->
    TeleVecOk sig g (appendTeleVals vs [TVCo co]) (appendTele ds [TeleCo l rt])
teleVecSnocCo sig g vs ds l rt co ok hc =
    case applyTeleTailCo ds vs l rt ok of
        Refl -> teleVecAppend sig g vs ds [TVCo co] [TeleCo l rt] ok (TVCoer hc TVNil)

--------------------------------------------------------------------------------
-- Part 3: Lemma C.32 (Telescope coercion instantiation)
--------------------------------------------------------------------------------

-- | One coercion-instantiation argument matching one telescope binder.
data TeleCoArg
    = TCInst Co
    | TCInstR Co
    | TCCoInst Co Co
    deriving (Eq, Show)

-- | Apply one coercion-instantiation argument to a coercion.
instTeleCoStep :: Co -> TeleCoArg -> Co
instTeleCoStep co (TCInst arg) = CoInst co arg
instTeleCoStep co (TCInstR arg) = CoInstR co arg
instTeleCoStep co (TCCoInst c1 c2) = CoCoInst co c1 c2

-- | Build the left-associated coercion instantiation @co \@ g1 \@ g2 ...@.
instTeleCo :: Co -> List TeleCoArg -> Co
instTeleCo co [] = co
instTeleCo co (g0 : gs) = instTeleCo (instTeleCoStep co g0) gs

-- | Concatenate two coercion-instantiation argument lists.
appendTeleCoArgs :: List TeleCoArg -> List TeleCoArg -> List TeleCoArg
appendTeleCoArgs [] gs2 = gs2
appendTeleCoArgs (g0 : gs1) gs2 = g0 : appendTeleCoArgs gs1 gs2

-- | Reflexive coercion-instantiation step for one binder and value.
reflTeleCoArg :: TeleEntry -> TeleVal -> TeleCoArg
reflTeleCoArg (TeleAll _ _ _) (TVTy t) = TCInst (CoRefl t)
reflTeleCoArg (TeleAll _ _ _) (TVCo co) = TCCoInst co co
reflTeleCoArg (TelePi _ _ _ _) (TVTy t) = TCInstR (CoRefl t)
reflTeleCoArg (TelePi _ _ _ _) (TVCo co) = TCCoInst co co
reflTeleCoArg (TeleCo _ _) (TVTy t) = TCInst (CoRefl t)
reflTeleCoArg (TeleCo _ _) (TVCo co) = TCCoInst co co

-- | Build the reflexive coercion-instantiation list for a typed argument vector.
reflTeleCoArgs :: List TeleEntry -> List TeleVal -> List TeleCoArg
reflTeleCoArgs [] _ = []
reflTeleCoArgs (_ : _) [] = []
reflTeleCoArgs (d : ds) (v : vs) = reflTeleCoArg d v : reflTeleCoArgs ds vs

{- | @TeleCoVecOk sig g gs vs1 ds1 vs2 ds2@: coercion vector @gs@ relates
two heterogeneous argument vectors @vs1 : ds1@ and @vs2 : ds2@.
-}
type TeleCoVecOk ::
    Sig -> List Entry -> List TeleCoArg -> List TeleVal -> List TeleEntry -> List TeleVal -> List TeleEntry -> Type
data TeleCoVecOk sig g gs vs1 ds1 vs2 ds2 where
    TCVNil :: TeleCoVecOk sig g [] [] [] [] []
    TCVAll ::
        CoHas sig g arg t1 t2 ->
        HasKind sig g t1 k1 ->
        HasKind sig g t2 k2 ->
        TeleCoVecOk sig g gs vs1 (substTele Zero (typeRepl t1) ds1) vs2 (substTele Zero (typeRepl t2) ds2) ->
        TeleCoVecOk sig g (TCInst arg : gs) (TVTy t1 : vs1) (TeleAll tm1 mf1 k1 : ds1) (TVTy t2 : vs2) (TeleAll tm2 mf2 k2 : ds2)
    TCVPi ::
        CoHas sig g arg t1 t2 ->
        HasKind sig g t1 (KTy a1) ->
        HasKind sig g t2 (KTy a2) ->
        TeleCoVecOk sig g gs vs1 (substTele Zero (typeRepl t1) ds1) vs2 (substTele Zero (typeRepl t2) ds2) ->
        TeleCoVecOk sig g (TCInstR arg : gs) (TVTy t1 : vs1) (TelePi tm1 vl mp1 a1 : ds1) (TVTy t2 : vs2) (TelePi tm2 vr mp2 a2 : ds2)
    TCVCoer ::
        CoHas sig g c1 l1 rt1 ->
        CoHas sig g c2 l2 rt2 ->
        TeleCoVecOk sig g gs vs1 (substTele Zero (coerRepl c1) ds1) vs2 (substTele Zero (coerRepl c2) ds2) ->
        TeleCoVecOk sig g (TCCoInst c1 c2 : gs) (TVCo c1 : vs1) (TeleCo l1 rt1 : ds1) (TVCo c2 : vs2) (TeleCo l2 rt2 : ds2)

-- | Extract the left argument vector derivation from 'TeleCoVecOk'.
teleCoVecLeft :: TeleCoVecOk sig g gs vs1 ds1 vs2 ds2 -> TeleVecOk sig g vs1 ds1
teleCoVecLeft TCVNil = TVNil
teleCoVecLeft (TCVAll _ ht1 _ rest) = TVAll ht1 (teleCoVecLeft rest)
teleCoVecLeft (TCVPi _ ht1 _ rest) = TVPi ht1 (teleCoVecLeft rest)
teleCoVecLeft (TCVCoer hc1 _ rest) = TVCoer hc1 (teleCoVecLeft rest)

-- | Extract the right argument vector derivation from 'TeleCoVecOk'.
teleCoVecRight :: TeleCoVecOk sig g gs vs1 ds1 vs2 ds2 -> TeleVecOk sig g vs2 ds2
teleCoVecRight TCVNil = TVNil
teleCoVecRight (TCVAll _ _ ht2 rest) = TVAll ht2 (teleCoVecRight rest)
teleCoVecRight (TCVPi _ _ ht2 rest) = TVPi ht2 (teleCoVecRight rest)
teleCoVecRight (TCVCoer _ hc2 rest) = TVCoer hc2 (teleCoVecRight rest)

-- | Substitution into a single binder preserves 'reflTeleCoArg'.
reflTeleCoArgSubst ::
    foreach (c :: Nat) (s :: Repl) (d :: TeleEntry) (v :: TeleVal) ->
    reflTeleCoArg (substTeleEntry c s d) v :~: reflTeleCoArg d v
reflTeleCoArgSubst _ _ (TeleAll _ _ _) v = case v of
    TVTy _ -> Refl
    TVCo _ -> Refl
reflTeleCoArgSubst _ _ (TelePi _ _ _ _) v = case v of
    TVTy _ -> Refl
    TVCo _ -> Refl
reflTeleCoArgSubst _ _ (TeleCo _ _) v = case v of
    TVTy _ -> Refl
    TVCo _ -> Refl

-- | Substitution into a telescope preserves 'reflTeleCoArgs'.
reflTeleCoArgsSubst ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) (vs :: List TeleVal) ->
    reflTeleCoArgs (substTele c s ds) vs :~: reflTeleCoArgs ds vs
reflTeleCoArgsSubst _ _ [] _ = Refl
reflTeleCoArgsSubst c s (d : ds) vs = case vs of
    [] -> Refl
    v : vs' -> case reflTeleCoArgSubst c s d v of
        Refl -> case reflTeleCoArgsSubst (Succ c) (shiftRepl Zero s) ds vs' of
            Refl -> Refl

-- | Lift a typed telescope vector to a reflexive 'TeleCoVecOk'.
teleCoVecRefl ::
    foreach (ds :: List TeleEntry) (vs :: List TeleVal) ->
    TeleVecOk sig g vs ds ->
    TeleCoVecOk sig g (reflTeleCoArgs ds vs) vs ds vs ds
teleCoVecRefl ds vs ok = case ok of
    TVNil -> TCVNil
    TVAll ht rest -> case ds of
        TeleAll _ _ _ : ds' -> case vs of
            TVTy t : vs' -> case reflTeleCoArgsSubst Zero (typeRepl t) ds' vs' of
                Refl -> TCVAll (CRefl ht) ht ht (teleCoVecRefl (substTele Zero (typeRepl t) ds') vs' rest)
    TVPi ht rest -> case ds of
        TelePi _ _ _ _ : ds' -> case vs of
            TVTy t : vs' -> case reflTeleCoArgsSubst Zero (typeRepl t) ds' vs' of
                Refl -> TCVPi (CRefl ht) ht ht (teleCoVecRefl (substTele Zero (typeRepl t) ds') vs' rest)
    TVCoer hc rest -> case ds of
        TeleCo _ _ : ds' -> case vs of
            TVCo co : vs' -> case reflTeleCoArgsSubst Zero (coerRepl co) ds' vs' of
                Refl -> TCVCoer hc hc (teleCoVecRefl (substTele Zero (coerRepl co) ds') vs' rest)

-- | Concatenate two 'TeleCoVecOk' derivations.
teleCoVecAppend ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (gs1 :: List TeleCoArg)
        (vs1 :: List TeleVal)
        (ds1 :: List TeleEntry)
        (vs2 :: List TeleVal)
        (ds2 :: List TeleEntry)
        (gs2 :: List TeleCoArg)
        (ws1 :: List TeleVal)
        (es1 :: List TeleEntry)
        (ws2 :: List TeleVal)
        (es2 :: List TeleEntry) ->
    TeleCoVecOk sig g gs1 vs1 ds1 vs2 ds2 ->
    TeleCoVecOk sig g gs2 ws1 (applyTeleTail ds1 vs1 es1) ws2 (applyTeleTail ds2 vs2 es2) ->
    TeleCoVecOk sig g (appendTeleCoArgs gs1 gs2) (appendTeleVals vs1 ws1) (appendTele ds1 es1) (appendTeleVals vs2 ws2) (appendTele ds2 es2)
teleCoVecAppend sig g gs1 vs1 ds1 vs2 ds2 gs2 ws1 es1 ws2 es2 ok1 ok2 = case ok1 of
    TCVNil -> ok2
    TCVAll darg ht1 ht2 rest1 -> case gs1 of
        TCInst _ : gs1' -> case vs1 of
            TVTy t1 : vs1' -> case ds1 of
                TeleAll _ _ _ : ds1' -> case vs2 of
                    TVTy t2 : vs2' -> case ds2 of
                        TeleAll _ _ _ : ds2' -> case substTeleAppend Zero (typeRepl t1) ds1' es1 of
                            Refl -> case substTeleAppend Zero (typeRepl t2) ds2' es2 of
                                Refl ->
                                    TCVAll
                                        darg
                                        ht1
                                        ht2
                                        ( teleCoVecAppend
                                            sig
                                            g
                                            gs1'
                                            vs1'
                                            (substTele Zero (typeRepl t1) ds1')
                                            vs2'
                                            (substTele Zero (typeRepl t2) ds2')
                                            gs2
                                            ws1
                                            (substTeleTail Zero (typeRepl t1) ds1' es1)
                                            ws2
                                            (substTeleTail Zero (typeRepl t2) ds2' es2)
                                            rest1
                                            ok2
                                        )
    TCVPi darg ht1 ht2 rest1 -> case gs1 of
        TCInstR _ : gs1' -> case vs1 of
            TVTy t1 : vs1' -> case ds1 of
                TelePi _ _ _ _ : ds1' -> case vs2 of
                    TVTy t2 : vs2' -> case ds2 of
                        TelePi _ _ _ _ : ds2' -> case substTeleAppend Zero (typeRepl t1) ds1' es1 of
                            Refl -> case substTeleAppend Zero (typeRepl t2) ds2' es2 of
                                Refl ->
                                    TCVPi
                                        darg
                                        ht1
                                        ht2
                                        ( teleCoVecAppend
                                            sig
                                            g
                                            gs1'
                                            vs1'
                                            (substTele Zero (typeRepl t1) ds1')
                                            vs2'
                                            (substTele Zero (typeRepl t2) ds2')
                                            gs2
                                            ws1
                                            (substTeleTail Zero (typeRepl t1) ds1' es1)
                                            ws2
                                            (substTeleTail Zero (typeRepl t2) ds2' es2)
                                            rest1
                                            ok2
                                        )
    TCVCoer hc1 hc2 rest1 -> case gs1 of
        TCCoInst _ _ : gs1' -> case vs1 of
            TVCo c1 : vs1' -> case ds1 of
                TeleCo _ _ : ds1' -> case vs2 of
                    TVCo c2 : vs2' -> case ds2 of
                        TeleCo _ _ : ds2' -> case substTeleAppend Zero (coerRepl c1) ds1' es1 of
                            Refl -> case substTeleAppend Zero (coerRepl c2) ds2' es2 of
                                Refl ->
                                    TCVCoer
                                        hc1
                                        hc2
                                        ( teleCoVecAppend
                                            sig
                                            g
                                            gs1'
                                            vs1'
                                            (substTele Zero (coerRepl c1) ds1')
                                            vs2'
                                            (substTele Zero (coerRepl c2) ds2')
                                            gs2
                                            ws1
                                            (substTeleTail Zero (coerRepl c1) ds1' es1)
                                            ws2
                                            (substTeleTail Zero (coerRepl c2) ds2' es2)
                                            rest1
                                            ok2
                                        )

-- | Lemma C.32 (Instantiating a coercion with a vector of coercions @eta \@ gamma_bar@).
teleInstCo ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (co :: Co)
        (gs :: List TeleCoArg)
        (vs1 :: List TeleVal)
        (ds1 :: List TeleEntry)
        (r1 :: Ty)
        (vs2 :: List TeleVal)
        (ds2 :: List TeleEntry)
        (r2 :: Ty) ->
    CoHas sig g co (teleTy ds1 r1) (teleTy ds2 r2) ->
    TeleCoVecOk sig g gs vs1 ds1 vs2 ds2 ->
    CoHas sig g (instTeleCo co gs) (applyTeleVals ds1 vs1 r1) (applyTeleVals ds2 vs2 r2)
teleInstCo sig g co gs vs1 ds1 r1 vs2 ds2 r2 dco ok = case ok of
    TCVNil -> dco
    TCVAll darg ht1 ht2 rest -> case gs of
        TCInst arg : gs' -> case vs1 of
            TVTy t1 : vs1' -> case ds1 of
                TeleAll _ _ _ : ds1' -> case vs2 of
                    TVTy t2 : vs2' -> case ds2 of
                        TeleAll _ _ _ : ds2' -> case substTeleTy Zero (typeRepl t1) ds1' r1 of
                            Refl -> case substTeleTy Zero (typeRepl t2) ds2' r2 of
                                Refl ->
                                    teleInstCo
                                        sig
                                        g
                                        (CoInst co arg)
                                        gs'
                                        vs1'
                                        (substTele Zero (typeRepl t1) ds1')
                                        (substTeleBody Zero (typeRepl t1) ds1' r1)
                                        vs2'
                                        (substTele Zero (typeRepl t2) ds2')
                                        (substTeleBody Zero (typeRepl t2) ds2' r2)
                                        (CInst dco darg ht1 ht2)
                                        rest
    TCVPi darg ht1 ht2 rest -> case gs of
        TCInstR arg : gs' -> case vs1 of
            TVTy t1 : vs1' -> case ds1 of
                TelePi _ _ _ _ : ds1' -> case vs2 of
                    TVTy t2 : vs2' -> case ds2 of
                        TelePi _ _ _ _ : ds2' -> case substTeleTy Zero (typeRepl t1) ds1' r1 of
                            Refl -> case substTeleTy Zero (typeRepl t2) ds2' r2 of
                                Refl ->
                                    teleInstCo
                                        sig
                                        g
                                        (CoInstR co arg)
                                        gs'
                                        vs1'
                                        (substTele Zero (typeRepl t1) ds1')
                                        (substTeleBody Zero (typeRepl t1) ds1' r1)
                                        vs2'
                                        (substTele Zero (typeRepl t2) ds2')
                                        (substTeleBody Zero (typeRepl t2) ds2' r2)
                                        (CInstR dco darg ht1 ht2)
                                        rest
    TCVCoer hc1 hc2 rest -> case gs of
        TCCoInst c1 c2 : gs' -> case vs1 of
            TVCo _ : vs1' -> case ds1 of
                TeleCo _ _ : ds1' -> case vs2 of
                    TVCo _ : vs2' -> case ds2 of
                        TeleCo _ _ : ds2' -> case substTeleTy Zero (coerRepl c1) ds1' r1 of
                            Refl -> case substTeleTy Zero (coerRepl c2) ds2' r2 of
                                Refl ->
                                    teleInstCo
                                        sig
                                        g
                                        (CoCoInst co c1 c2)
                                        gs'
                                        vs1'
                                        (substTele Zero (coerRepl c1) ds1')
                                        (substTeleBody Zero (coerRepl c1) ds1' r1)
                                        vs2'
                                        (substTele Zero (coerRepl c2) ds2')
                                        (substTeleBody Zero (coerRepl c2) ds2' r2)
                                        (CCoInst dco hc1 hc2)
                                        rest

--------------------------------------------------------------------------------
-- Part 4: Bridge from KArgs / CoArgs to TeleVecOk / TeleCoVecOk
--------------------------------------------------------------------------------

-- | Convert a parameter-kind telescope with a partial environment to a 'TeleAll' telescope.
kindsToTeleEnvD :: Nat -> Ty -> List Arg -> List Kind -> List TeleEntry
kindsToTeleEnvD _ _ _ [] = []
kindsToTeleEnvD d mf env (k : ks) =
    TeleAll ModeP mf (substParamsKindD d env k)
        : kindsToTeleEnvD (Succ d) (shiftTy Zero mf) (ArgTy (TVar Zero) : shiftArgs Zero env) ks

-- | Convert a closed parameter-kind telescope to a 'TeleAll' telescope.
kindsToTele :: Ty -> List Kind -> List TeleEntry
kindsToTele mf ks = kindsToTeleEnvD Zero mf [] ks

-- | Wrap a list of types as 'TVTy' telescope values.
tyVals :: List Ty -> List TeleVal
tyVals [] = []
tyVals (t : ts) = TVTy t : tyVals ts

-- | Wrap a list of nominal coercions as 'TCInst' instantiation arguments.
coArgsToTeleCoArgs :: List Co -> List TeleCoArg
coArgsToTeleCoArgs [] = []
coArgsToTeleCoArgs (c : cs) = TCInst c : coArgsToTeleCoArgs cs

-- | Shifting preserves a dummy type-entry coercion at position @x@.
typeEntryShiftLocal ::
    foreach (ts :: List Arg) (x :: Nat) ->
    argCo (argAt ts x) :~: CoRefl unitBody ->
    argCo (argAt (shiftArgs Zero ts) x) :~: CoRefl unitBody
typeEntryShiftLocal ts x te = case shiftArgCoAt Zero ts x of
    Refl -> case te of
        Refl -> Refl

-- | Single-variable substitution moves into 'kindsToTeleEnvD'.
substKindsToTeleEnvD ::
    foreach (d :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (mf :: Ty) (env :: List Arg) ->
    argCo (argAt env d) :~: CoRefl unitBody ->
    foreach (ks :: List Kind) ->
    substTele
        d
        (cohRepl (CoRefl unitBody) e0)
        (kindsToTeleEnvD (Succ d) mf env ks)
        :~: kindsToTeleEnvD
                d
                (substTy d (cohRepl (CoRefl unitBody) e0) mf)
                (substArgs d (cohRepl (CoRefl unitBody) e0) env)
                ks
substKindsToTeleEnvD _ _ _ _ _ _ [] = Refl
substKindsToTeleEnvD d e0 ur mf env te (k : ks) =
    case substParamsInstDK d e0 ur env te k of
        Refl -> case shiftCohRepl Zero (CoRefl unitBody) e0 of
            Refl -> case shiftSubstTy Zero d LEZero (cohRepl (CoRefl unitBody) e0) mf of
                Refl -> case shiftSubstArgs Zero d LEZero (cohRepl (CoRefl unitBody) e0) env of
                    Refl ->
                        case substKindsToTeleEnvD
                            (Succ d)
                            (shiftE Zero e0)
                            (shiftUR Zero e0 ur)
                            (shiftTy Zero mf)
                            (ArgTy (TVar Zero) : shiftArgs Zero env)
                            (typeEntryShiftLocal env d te)
                            ks of
                            Refl -> Refl

-- | Step one 'KArgs' argument into 'kindsToTeleEnvD'.
substKindsToTeleStep ::
    foreach (t :: Ty) (mf :: Ty) (env :: List Ty) (ks :: List Kind) ->
    HasKind sig g t k0 ->
    substTele Zero (typeRepl t) (kindsToTeleEnvD (Succ Zero) (shiftTy Zero mf) (ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env)) ks)
        :~: kindsToTeleEnvD Zero mf (tyArgs (t : env)) ks
substKindsToTeleStep t mf env ks ht =
    case kindedCanon t ht of
        Refl ->
            case substKindsToTeleEnvD
                Zero
                (unreflect t)
                Refl
                (shiftTy Zero mf)
                (ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env))
                Refl
                ks of
                Refl -> case substShiftTy Zero (typeRepl t) mf of
                    Refl -> case substShiftArgs Zero (typeRepl t) (tyArgs env) of
                        Refl -> Refl

-- | Convert a 'KArgs' derivation to a 'TeleVecOk' derivation over 'kindsToTeleEnvD'.
kargsToTeleVec ::
    foreach (sig :: Sig) (g :: List Entry) (mf :: Ty) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    KArgs sig g ts ks env ->
    TeleVecOk sig g (tyVals ts) (kindsToTeleEnvD Zero mf (tyArgs env) ks)
kargsToTeleVec sig g mf ts ks env ka = case ka of
    KArgsNil -> TVNil
    KArgsCons ht rest -> case ts of
        t : ts' -> case ks of
            _ : ks' -> case substKindsToTeleStep t mf env ks' ht of
                Refl -> TVAll ht (kargsToTeleVec sig g mf ts' ks' (t : env) rest)

-- | Convert 'CoArgs' and paired 'KArgs' derivations into a 'TeleCoVecOk' derivation.
kargsCoToTeleCoVec ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (mf1 :: Ty)
        (mf2 :: Ty)
        (cs :: List Co)
        (ts1 :: List Ty)
        (ks1 :: List Kind)
        (env1 :: List Ty)
        (ts2 :: List Ty)
        (ks2 :: List Kind)
        (env2 :: List Ty) ->
    CoArgs sig g cs ts1 ts2 ->
    KArgs sig g ts1 ks1 env1 ->
    KArgs sig g ts2 ks2 env2 ->
    TeleCoVecOk
        sig
        g
        (coArgsToTeleCoArgs cs)
        (tyVals ts1)
        (kindsToTeleEnvD Zero mf1 (tyArgs env1) ks1)
        (tyVals ts2)
        (kindsToTeleEnvD Zero mf2 (tyArgs env2) ks2)
kargsCoToTeleCoVec sig g mf1 mf2 cs ts1 ks1 env1 ts2 ks2 env2 dcs ka1 ka2 = case dcs of
    CoArgsNil -> case ka1 of
        KArgsNil -> case ka2 of
            KArgsNil -> TCVNil
    CoArgsCons dc dcs' -> case cs of
        _ : cs' -> case ka1 of
            KArgsCons ht1 ka1' -> case ka2 of
                KArgsCons ht2 ka2' -> case ts1 of
                    t1 : ts1' -> case ks1 of
                        _ : ks1' -> case ts2 of
                            t2 : ts2' -> case ks2 of
                                _ : ks2' -> case substKindsToTeleStep t1 mf1 env1 ks1' ht1 of
                                    Refl -> case substKindsToTeleStep t2 mf2 env2 ks2' ht2 of
                                        Refl ->
                                            TCVAll
                                                dc
                                                ht1
                                                ht2
                                                (kargsCoToTeleCoVec sig g mf1 mf2 cs' ts1' ks1' (t1 : env1) ts2' ks2' (t2 : env2) dcs' ka1' ka2')

-- | Instantiate a nominal coercion across 'kindsToTele' quantifiers from 'CoArgs' and 'KArgs'.
kargsInstCo ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (co :: Co)
        (mf1 :: Ty)
        (mf2 :: Ty)
        (cs :: List Co)
        (ts1 :: List Ty)
        (ks1 :: List Kind)
        (r1 :: Ty)
        (ts2 :: List Ty)
        (ks2 :: List Kind)
        (r2 :: Ty) ->
    CoHas sig g co (teleTy (kindsToTele mf1 ks1) r1) (teleTy (kindsToTele mf2 ks2) r2) ->
    CoArgs sig g cs ts1 ts2 ->
    KArgs sig g ts1 ks1 [] ->
    KArgs sig g ts2 ks2 [] ->
    CoHas
        sig
        g
        (instTeleCo co (coArgsToTeleCoArgs cs))
        (applyTeleVals (kindsToTele mf1 ks1) (tyVals ts1) r1)
        (applyTeleVals (kindsToTele mf2 ks2) (tyVals ts2) r2)
kargsInstCo sig g co mf1 mf2 cs ts1 ks1 r1 ts2 ks2 r2 dco dcs ka1 ka2 =
    teleInstCo
        sig
        g
        co
        (coArgsToTeleCoArgs cs)
        (tyVals ts1)
        (kindsToTele mf1 ks1)
        r1
        (tyVals ts2)
        (kindsToTele mf2 ks2)
        r2
        dco
        (kargsCoToTeleCoVec sig g mf1 mf2 cs ts1 ks1 [] ts2 ks2 [] dcs ka1 ka2)
