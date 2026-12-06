{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Sound-by-construction elaborator for Surface Dependent Haskell.

This module composes the untrusted named-to-de-Bruijn resolver
("DHCore.Dep.Surface.Resolve") with the verified kernel checker
("DHCore.Dep.Check") and module environment ("DHCore.Dep.Env"). Every
successful elaboration returns genuine kernel derivations ('WfSig',
'CheckedDefs', 'HasType'), so elaboration soundness holds by construction with
zero trusted elaborator code.

See Note [Sound-by-construction surface elaboration].
-}
module DHCore.Dep.Surface.Elaborate (
    -- * Verified elaboration witnesses
    ElaboratedSig (..),
    ElaboratedModule (..),
    ElaboratedAnyModule (..),
    ElaboratedOpenProgram (..),
    ElaboratedProgram (..),

    -- * Elaboration entry points
    elaborateSig (..),
    elaborateModule (..),
    elaborateModuleWithAssumptions (..),
    elaborateOpenProgram (..),
    elaborateProgram (..),
    elaborateProgramAt (..),

    -- * Compile-time acceptance predicate
    acceptsSurface (..),

    -- * End-to-end raw-byte parsing and elaboration
    BytesError (..),
    BytesResult (..),
    elaborateModuleBytes (..),
    elaborateAnyModuleBytes (..),
    elaborateOpenBytes (..),
    elaborateBytes (..),
    acceptsBytes (..),
) where

import DHCore.Dep.Check (
    CheckRoles,
    InferredIn (..),
    checkedRolesOf,
    synthInContext,
    wfSig,
 )
import DHCore.Dep.Env (
    CheckedDefs (..),
    CheckedExt (..),
    ClosedTerm (..),
    EnvMode (..),
    TransparentExt (..),
    closeCheckedDefs,
    extendAssumedIn,
    extendCheckedIn,
    extendTransparentIn,
 )
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Force (derivSize, wfSigSize)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Prim (Binary)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Surface.AST
import DHCore.Dep.Surface.Parse (ParseError, ParseResult (..), parseModule, parseProgram)
import DHCore.Dep.Surface.Resolve (
    ResolvedDef (..),
    ResolvedModule (..),
    ResolvedProgram (..),
    SigEnv (..),
    resolveClosedTy,
    resolveModule,
    resolveProgram,
    resolveSig,
 )
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.Dep.Typing (Entry (..), HasType, WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Sound-by-construction surface elaboration]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The surface elaborator is split into two phases:

  1. "DHCore.Dep.Surface.Resolve" resolves named declarations, types,
     coercions, expressions, and module telescopes into de Bruijn syntax.
  2. This module checks every resolved signature ('wfSig'), every top-level
     definition ('extendCheckedIn', 'extendTransparentIn', 'extendAssumedIn'),
     and every entry expression ('synthInContext'), then closes complete
     programs with 'closeCheckedDefs' into closed @HasType sig [] e a@.

Because each elaboration entry point returns the actual kernel derivations, a
bug in the resolver can at worst cause a well-typed surface program to be
rejected; it can never produce a witness for an ill-formed signature or
ill-typed term.
-}

-- | A verified surface signature carrying its 'WfSig' derivation.
data ElaboratedSig where
    ElaboratedSig ::
        foreach (sig :: Sig) ->
        SigEnv ->
        WfSig sig ->
        ElaboratedSig

-- | A verified surface module telescope carrying 'WfSig' and 'CheckedDefs'.
type ElaboratedModule :: EnvMode -> Type
data ElaboratedModule m where
    ElaboratedModule ::
        foreach (sig :: Sig) (g :: List Entry) ->
        SigEnv ->
        List ResolvedDef ->
        WfSig sig ->
        CheckedDefs m sig g ->
        ElaboratedModule m

-- | A verified surface module telescope whose assumption mode is existential.
data ElaboratedAnyModule where
    ElaboratedAnyModule ::
        forall (m :: EnvMode).
        foreach (sig :: Sig) (g :: List Entry) ->
        SigEnv ->
        List ResolvedDef ->
        WfSig sig ->
        CheckedDefs m sig g ->
        ElaboratedAnyModule

-- | A verified complete surface program retaining both open and closed witnesses.
data ElaboratedOpenProgram where
    ElaboratedOpenProgram ::
        foreach (sig :: Sig) (g :: List Entry) (openE :: Expr) (openA :: Ty) (closedE :: Expr) (closedA :: Ty) ->
        SigEnv ->
        List ResolvedDef ->
        WfSig sig ->
        CheckedDefs Complete sig g ->
        HasType sig g openE openA ->
        HasType sig [] closedE closedA ->
        ElaboratedOpenProgram

-- | A verified closed surface program carrying 'WfSig' and closed 'HasType'.
data ElaboratedProgram where
    ElaboratedProgram ::
        foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
        WfSig sig ->
        HasType sig [] e a ->
        ElaboratedProgram

-- | Existential package for a finite verified complete definition telescope.
data CompleteDefsBox (sig :: Sig) where
    CompleteDefsBox ::
        foreach (n :: Nat) (g :: IC.Context n) ->
        WfCtx sig (IC.forgetContext g) ->
        CheckedDefs Complete sig (IC.forgetContext g) ->
        CompleteDefsBox sig

-- | Existential package for a finite verified telescope allowing assumptions.
data AnyDefsBox (sig :: Sig) where
    AnyDefsBox ::
        forall (sig :: Sig) (m :: EnvMode).
        foreach (n :: Nat) (g :: IC.Context n) ->
        WfCtx sig (IC.forgetContext g) ->
        CheckedDefs m sig (IC.forgetContext g) ->
        AnyDefsBox sig

-- | Elaborate and verify a list of surface declarations into 'WfSig'.
elaborateSig :: List SDecl -> ElabResult ElaboratedSig
elaborateSig decls = case resolveSig decls of
    ElabErr err -> ElabErr err
    ElabOk sigEnv@(MkSigEnv _ sig) -> case wfSig sig of
        Nothing -> ElabErr ErrIllFormedSig
        Just ws -> ElabOk (ElaboratedSig sig sigEnv ws)

-- | Check a complete telescope of top-level definitions (rejecting assumptions).
elaborateDefsComplete ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (n :: Nat) (g :: IC.Context n) ->
    WfCtx sig (IC.forgetContext g) ->
    CheckedDefs Complete sig (IC.forgetContext g) ->
    List ResolvedDef ->
    ElabResult (CompleteDefsBox sig)
elaborateDefsComplete _ _ n g wg defs [] = ElabOk (CompleteDefsBox n g wg defs)
elaborateDefsComplete sig cr n g wg defs (RDefOpaque nm ty e : rest) =
    case I.elaborateTy n n ty of
        Nothing -> ElabErr (ErrDefScopeFailed nm)
        Just (I.ImageTy (Is t) Refl) -> case I.elaborateE n n e of
            Nothing -> ElabErr (ErrDefScopeFailed nm)
            Just (I.ImageE (Is body) Refl) -> case extendCheckedIn sig cr g wg t body of
                Nothing -> ElabErr (ErrDefBodyFailed nm)
                Just (CheckedExt wg1 rt de) ->
                    elaborateDefsComplete
                        sig
                        cr
                        (Succ n)
                        (IC.Extend (IC.TermVar t) g)
                        wg1
                        (DefChecked (Is (I.forgetTy t)) (Is (I.forgetE body)) rt de defs)
                        rest
elaborateDefsComplete sig cr n g wg defs (RDefTransparent nm _ ty e : rest) =
    case I.elaborateTy n n ty of
        Nothing -> ElabErr (ErrDefScopeFailed nm)
        Just (I.ImageTy (Is t) Refl) -> case I.elaborateE n n e of
            Nothing -> ElabErr (ErrDefScopeFailed nm)
            Just (I.ImageE (Is body) Refl) -> case extendTransparentIn sig cr g wg t body of
                Nothing -> ElabErr (ErrDefBodyFailed nm)
                Just (TransparentExt (Is g2) eq2 wg2 rt de) -> case eq2 of
                    Refl ->
                        let defs2 = DefTransparent (Is (I.forgetTy t)) (Is (I.forgetE body)) rt de defs
                         in elaborateDefsComplete sig cr (Succ (Succ n)) g2 wg2 defs2 rest
elaborateDefsComplete _ _ _ _ _ _ (RDefAssumed nm _ : _) = ElabErr (ErrAssumedNotAllowed nm)

-- | Check a telescope of top-level definitions permitting explicit assumptions.
elaborateDefsAny ::
    forall (m :: EnvMode).
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (n :: Nat) (g :: IC.Context n) ->
    WfCtx sig (IC.forgetContext g) ->
    CheckedDefs m sig (IC.forgetContext g) ->
    List ResolvedDef ->
    ElabResult (AnyDefsBox sig)
elaborateDefsAny _ _ n g wg defs [] = ElabOk (AnyDefsBox n g wg defs)
elaborateDefsAny sig cr n g wg defs (RDefOpaque nm ty e : rest) =
    case I.elaborateTy n n ty of
        Nothing -> ElabErr (ErrDefScopeFailed nm)
        Just (I.ImageTy (Is t) Refl) -> case I.elaborateE n n e of
            Nothing -> ElabErr (ErrDefScopeFailed nm)
            Just (I.ImageE (Is body) Refl) -> case extendCheckedIn sig cr g wg t body of
                Nothing -> ElabErr (ErrDefBodyFailed nm)
                Just (CheckedExt wg1 rt de) ->
                    elaborateDefsAny
                        sig
                        cr
                        (Succ n)
                        (IC.Extend (IC.TermVar t) g)
                        wg1
                        (DefChecked (Is (I.forgetTy t)) (Is (I.forgetE body)) rt de defs)
                        rest
elaborateDefsAny sig cr n g wg defs (RDefTransparent nm _ ty e : rest) =
    case I.elaborateTy n n ty of
        Nothing -> ElabErr (ErrDefScopeFailed nm)
        Just (I.ImageTy (Is t) Refl) -> case I.elaborateE n n e of
            Nothing -> ElabErr (ErrDefScopeFailed nm)
            Just (I.ImageE (Is body) Refl) -> case extendTransparentIn sig cr g wg t body of
                Nothing -> ElabErr (ErrDefBodyFailed nm)
                Just (TransparentExt (Is g2) eq2 wg2 rt de) -> case eq2 of
                    Refl ->
                        let defs2 = DefTransparent (Is (I.forgetTy t)) (Is (I.forgetE body)) rt de defs
                         in elaborateDefsAny sig cr (Succ (Succ n)) g2 wg2 defs2 rest
elaborateDefsAny sig cr n g wg defs (RDefAssumed nm ty : rest) =
    case I.elaborateTy n n ty of
        Nothing -> ElabErr (ErrDefScopeFailed nm)
        Just (I.ImageTy (Is t) Refl) -> case extendAssumedIn sig cr g wg t of
            Nothing -> ElabErr (ErrDefTypeFailed nm)
            Just rt ->
                elaborateDefsAny
                    sig
                    cr
                    (Succ n)
                    (IC.Extend (IC.TermVar t) g)
                    (ExtendCtx (TermEntry rt) wg)
                    (DefAssumed (Is (I.forgetTy t)) rt defs)
                    rest

-- | Elaborate and verify a complete surface module with zero assumptions.
elaborateModule :: SModule -> ElabResult (ElaboratedModule Complete)
elaborateModule smod = case resolveModule smod of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedModule sigEnv@(MkSigEnv _ sig) rdefs _) -> case wfSig sig of
        Nothing -> ElabErr ErrIllFormedSig
        Just ws ->
            let cr = checkedRolesOf sig ws
             in case elaborateDefsComplete sig cr Zero IC.Empty EmptyCtx DefsEmpty rdefs of
                    ElabErr err -> ElabErr err
                    ElabOk (CompleteDefsBox _ g _ defs) ->
                        ElabOk (ElaboratedModule sig (IC.forgetContext g) sigEnv rdefs ws defs)

-- | Elaborate and verify a surface module that may contain explicit 'SDefAssumed' entries.
elaborateModuleWithAssumptions :: SModule -> ElabResult ElaboratedAnyModule
elaborateModuleWithAssumptions smod = case resolveModule smod of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedModule sigEnv@(MkSigEnv _ sig) rdefs _) -> case wfSig sig of
        Nothing -> ElabErr ErrIllFormedSig
        Just ws ->
            let cr = checkedRolesOf sig ws
             in case elaborateDefsAny sig cr Zero IC.Empty EmptyCtx DefsEmpty rdefs of
                    ElabErr err -> ElabErr err
                    ElabOk (AnyDefsBox _ g _ defs) ->
                        ElabOk (ElaboratedAnyModule sig (IC.forgetContext g) sigEnv rdefs ws defs)

-- | Elaborate a complete surface program, retaining both its open module telescope and closed witness.
elaborateOpenProgram :: SProgram -> ElabResult ElaboratedOpenProgram
elaborateOpenProgram prog = case resolveProgram prog of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedProgram sigEnv@(MkSigEnv _ sig) rdefs entry) -> case wfSig sig of
        Nothing -> ElabErr ErrIllFormedSig
        Just ws ->
            let cr = checkedRolesOf sig ws
             in case elaborateDefsComplete sig cr Zero IC.Empty EmptyCtx DefsEmpty rdefs of
                    ElabErr err -> ElabErr err
                    ElabOk (CompleteDefsBox n g wg defs) -> case I.elaborateE n n entry of
                        Nothing -> ElabErr ErrEntryScopeFailed
                        Just (I.ImageE (Is scopedEntry) Refl) -> case synthInContext sig cr g wg scopedEntry of
                            Nothing -> ElabErr ErrEntryCheckFailed
                            Just (InferredIn (Is openTy) openD) ->
                                case closeCheckedDefs sig (IC.forgetContext g) defs (I.forgetE scopedEntry) (I.forgetTy openTy) openD of
                                    ClosedTerm (Is closedE) (Is closedA) closedD ->
                                        ElabOk
                                            ( ElaboratedOpenProgram
                                                sig
                                                (IC.forgetContext g)
                                                (I.forgetE scopedEntry)
                                                (I.forgetTy openTy)
                                                closedE
                                                closedA
                                                sigEnv
                                                rdefs
                                                ws
                                                defs
                                                openD
                                                closedD
                                            )

-- | Elaborate a complete surface program into a closed verified 'HasType' witness.
elaborateProgram :: SProgram -> ElabResult ElaboratedProgram
elaborateProgram prog = case elaborateOpenProgram prog of
    ElabErr err -> ElabErr err
    ElabOk (ElaboratedOpenProgram sig _ _ _ closedE closedA _ _ ws _ _ closedD) ->
        ElabOk (ElaboratedProgram sig closedE closedA ws closedD)

-- | Elaborate a complete surface program and verify its closed type equals an expected surface type.
elaborateProgramAt :: SProgram -> STy -> ElabResult ElaboratedProgram
elaborateProgramAt prog expectedSty = case elaborateOpenProgram prog of
    ElabErr err -> ElabErr err
    ElabOk (ElaboratedOpenProgram sig _ _ _ closedE closedA sigEnv _ ws _ _ closedD) ->
        case resolveClosedTy sigEnv expectedSty of
            ElabErr err -> ElabErr err
            ElabOk expectedTy -> case eqTy closedA expectedTy of
                Nothing -> ElabErr ErrEntryTypeMismatch
                Just Refl -> ElabOk (ElaboratedProgram sig closedE closedA ws closedD)

-- | Decide whether the surface frontend accepts a program, forcing both kernel derivations.
acceptsSurface :: SProgram -> Bool
acceptsSurface prog = case elaborateProgram prog of
    ElabErr _ -> False
    ElabOk (ElaboratedProgram _ _ _ ws d) -> wfSigSize ws > 0 && derivSize d > 0

-- | Combined diagnostic for raw-byte parsing followed by surface elaboration.
data BytesError
    = BytesParseErr ParseError
    | BytesElabErr SurfaceError
    deriving (Eq, Show)

-- | Pure algebraic outcome of parsing and elaborating raw @.dhs@ bytes.
data BytesResult a
    = BytesErr BytesError
    | BytesOk a
    deriving (Eq, Show)

-- | Parse and elaborate raw @.dhs@ bytes into a verified complete module.
elaborateModuleBytes :: List Binary -> BytesResult (ElaboratedModule Complete)
elaborateModuleBytes bs = case parseModule bs of
    ParseErr err -> BytesErr (BytesParseErr err)
    ParseOk smod -> case elaborateModule smod of
        ElabErr err -> BytesErr (BytesElabErr err)
        ElabOk emod -> BytesOk emod

-- | Parse and elaborate raw @.dhs@ bytes into a verified module allowing explicit assumptions.
elaborateAnyModuleBytes :: List Binary -> BytesResult ElaboratedAnyModule
elaborateAnyModuleBytes bs = case parseModule bs of
    ParseErr err -> BytesErr (BytesParseErr err)
    ParseOk smod -> case elaborateModuleWithAssumptions smod of
        ElabErr err -> BytesErr (BytesElabErr err)
        ElabOk emod -> BytesOk emod

-- | Parse and elaborate raw @.dhs@ bytes, retaining both open and closed witnesses.
elaborateOpenBytes :: List Binary -> BytesResult ElaboratedOpenProgram
elaborateOpenBytes bs = case parseProgram bs of
    ParseErr err -> BytesErr (BytesParseErr err)
    ParseOk prog -> case elaborateOpenProgram prog of
        ElabErr err -> BytesErr (BytesElabErr err)
        ElabOk eprog -> BytesOk eprog

-- | Parse and elaborate raw @.dhs@ bytes into a closed verified 'ElaboratedProgram'.
elaborateBytes :: List Binary -> BytesResult ElaboratedProgram
elaborateBytes bs = case parseProgram bs of
    ParseErr err -> BytesErr (BytesParseErr err)
    ParseOk prog -> case elaborateProgram prog of
        ElabErr err -> BytesErr (BytesElabErr err)
        ElabOk eprog -> BytesOk eprog

-- | Decide whether the verified frontend accepts raw @.dhs@ bytes, forcing both derivations.
acceptsBytes :: List Binary -> Bool
acceptsBytes bs = case elaborateBytes bs of
    BytesErr _ -> False
    BytesOk (ElaboratedProgram _ _ _ ws d) -> wfSigSize ws > 0 && derivSize d > 0
