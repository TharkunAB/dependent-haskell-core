{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Named-to-de-Bruijn resolution for Surface Dependent Haskell.

This module translates named surface declarations, types, coercions,
expressions, and module telescopes ("DHCore.Dep.Surface.AST") into the raw
de Bruijn syntax of the second kernel ("DHCore.Dep.Syntax", "DHCore.Dep.Sig").
All functions are structurally recursive (or fuel-bounded on Peano 'Nat' for
'SCoEval') and require zero trust: "DHCore.Dep.Surface.Elaborate" validates
every resolved declaration, definition, and entry expression with the kernel
checker.

See Note [Two-pass declaration resolution],
Note [Transparent scope entries and zero-trust unfolding], and
Note [Structural resolution of named case arms].
-}
module DHCore.Dep.Surface.Resolve (
    -- * Resolution tables and outputs
    DeclTag (..),
    TypeMeta (..),
    ConMeta (..),
    RawSigTable (..),
    SigEnv (..),
    TransEntry (..),
    ScopeEntry (..),
    Scope,
    ResolvedDef (..),
    ResolvedModule (..),
    ResolvedProgram (..),

    -- * Top-level resolution entry points
    resolveSig (..),
    resolveKind (..),
    resolveTy (..),
    resolveKCo (..),
    resolveCo (..),
    resolveRCo (..),
    resolveSubMultCo (..),
    resolveExpr (..),
    resolveModule (..),
    resolveProgram (..),
    resolveClosedTy (..),

    -- * Internal resolution definitions exported for metatheory proofs
    ResEnv (..),
    FoundVar (..),
    ConArgsRes (..),
    CaseCtx (..),
    CaseRCtx (..),
    ResolvedAlt (..),
    ConSpec (..),
    CheckOk (..),
    DefsRes (..),
    lookupTypeMeta (..),
    lookupTypeByIdx (..),
    lookupConMeta (..),
    sameNat (..),
    lookupDeclAt (..),
    lookupVarAcc (..),
    lookupVar (..),
    pushName (..),
    pushMaybeName (..),
    envPush (..),
    envPushMaybe (..),
    lookupNewtypeDecl (..),
    lookupFamilyDecl (..),
    findConSpec (..),
    VanillaField (..),
    consMaybeVanillaField (..),
    extractVanillaFields (..),
    slotFieldPis (..),
    wrapCaseFieldLam (..),
    extendAltScope (..),
    wrapCaseAltBody (..),
    extendAltRScope (..),
    wrapCaseRAltBody (..),
    memName (..),
    checkUniqueResolved (..),
    findResolvedAlt (..),
    orderResolvedAltsAcc (..),
    orderResolvedAlts (..),
    resKind (..),
    resTy (..),
    resTys (..),
    resKCo (..),
    resCo (..),
    resCos (..),
    resRCo (..),
    resRArg (..),
    resRArgs (..),
    resSubMultCo (..),
    resConArgs (..),
    resAlts (..),
    resAltRs (..),
    resLitAlts (..),
    resExpr (..),
    resExprs (..),
    resolveDefs (..),
) where

import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyPat (..))
import DHCore.Dep.Fresh (freshFlagTy (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..), caseFieldMult (..), galtTy (..))
import DHCore.Dep.Surface.AST
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    Expr (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SlotTag (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    applyArgs (..),
    coerRepl (..),
    reflect (..),
    repRepl (..),
    revTys (..),
    shiftArgs (..),
    shiftE (..),
    shiftEN (..),
    shiftEs (..),
    shiftTy (..),
    shiftTyN (..),
    shiftTys (..),
    sizeOrdPred (..),
    substE (..),
    substParamsD (..),
    substParamsKindD (..),
    tConSpine (..),
    termRepl (..),
    tyArgs (..),
    typeRepl (..),
 )
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Two-pass declaration resolution]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Datatypes in a signature can refer to themselves and to later datatypes in
mutually recursive groups. Pass 1 ('collectSigMeta') assigns each declaration a
signature index and records each constructor's index, newtype flag, and
'SlotTag' sequence directly from surface syntax. Pass 2 ('resolveDecls') then
resolves every parameter kind, constructor slot, and newtype representation
against the complete 'RawSigTable'. Once Pass 2 finishes, 'SigEnv' pairs the
'RawSigTable' with the resolved 'Sig' so case expressions can wrap named arms
with the exact instantiated slot types of 'DHCore.Dep.Sig.galtTy' and
'DHCore.Dep.Syntax.altTy'.
-}

{- Note [Transparent scope entries and zero-trust unfolding]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A transparent top-level definition @SDefTransparent valName eqName ty body@
extends "DHCore.Dep.Env" with two telescope entries: @ERet ty@ at index 1 and
@ECoer (TVar Zero) (shiftTy Zero (reflect body))@ at index 0.

'Scope' mirrors this layout verbatim by pushing @MkScopeEntry (Just valName)
(HasTrans ty body)@ followed immediately by @MkScopeEntry (Just eqName)
NoTrans@. When 'SCoUnfold' or 'SCoEval' finds @valName@ at index @Succ eqIdx@,
its unfolding coercion lives at @CoVar eqIdx@, and shifting @ty@ and @body@ by
@Succ (Succ eqIdx)@ brings them into the current scope. The resolver emits a
standard 3-step kernel coercion (@CoSym (CoStep ...) ; CoCall wrap [CoVar eqIdx]
; CoStep ...@) that "DHCore.Dep.Check" verifies from scratch.
-}

{- Note [Structural resolution of named case arms]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Surface case expressions ('SECase', 'SECaseR') accept named alternatives in any
order, while the kernel requires positional alternatives in declaration order.
To keep the mutually recursive syntax resolver 100% size-change terminating
(SCT) without hitting GHC's graph-closure limit, 'resolveAlts' and
'resolveAltRs' traverse the surface alternative list structurally, computing
each arm's extended scope and wrapping its resolved body via non-recursive
helpers outside the SCC. A separate post-pass ('orderResolvedAlts') then places
the already-resolved expressions in constructor declaration order and checks
that every constructor appears exactly once.
-}

-- | Kind of top-level signature declaration tracked in Pass 1.
data DeclTag
    = DeclData
    | DeclNew
    | DeclFam
    deriving (Eq, Show)

-- | Pass-1 metadata for one datatype, newtype, or type-family declaration.
data TypeMeta = MkTypeMeta Name Nat DeclTag (List Name)
    deriving (Eq, Show)

-- | Pass-1 metadata for one algebraic or newtype constructor.
data ConMeta = MkConMeta Name Nat Nat Bool (List SlotTag)
    deriving (Eq, Show)

-- | Pass-1 lookup tables for declaration and constructor names.
data RawSigTable = MkRawSigTable (List TypeMeta) (List ConMeta)
    deriving (Eq, Show)

-- | Resolution environment pairing Pass-1 name tables with the resolved signature.
data SigEnv = MkSigEnv RawSigTable Sig
    deriving (Eq, Show)

-- | Optional transparent definition metadata stored on a scope entry.
data TransEntry
    = NoTrans
    | HasTrans Ty Expr
    deriving (Eq, Show)

-- | One lexical binder in the single de Bruijn namespace.
data ScopeEntry = MkScopeEntry (Maybe Name) TransEntry
    deriving (Eq, Show)

-- | Lexical binder stack (index 'Zero' is the head).
type Scope = List ScopeEntry

-- | One resolved top-level definition ready for kernel checking.
data ResolvedDef
    = RDefOpaque Name Ty Expr
    | RDefTransparent Name Name Ty Expr
    | RDefAssumed Name Ty
    deriving (Eq, Show)

-- | Result of resolving a surface module.
data ResolvedModule = MkResolvedModule SigEnv (List ResolvedDef) Scope
    deriving (Eq, Show)

-- | Result of resolving a closed surface program.
data ResolvedProgram = MkResolvedProgram SigEnv (List ResolvedDef) Expr
    deriving (Eq, Show)

-- | Bundled resolution context kept to one argument for compact SCT graphs.
data ResEnv = MkResEnv SigEnv Scope

data CheckOk = CheckOk

--------------------------------------------------------------------------------
-- Pass 1: collect declaration and constructor metadata
--------------------------------------------------------------------------------

-- | Compute the kernel 'SlotTag' of one surface slot without resolving types.
slotTagOf :: SSlot -> SlotTag
slotTagOf (SSEx _ SKType) = TagTy
slotTagOf (SSEx _ (SKUnboxed _)) = TagTy
slotTagOf (SSEx _ (SKTy _)) = TagTyK
slotTagOf (SSEx _ (SKFun _ _ _ _)) = TagTyArr
slotTagOf (SSEx _ (SKFunTy _ _ _ _)) = TagTyArr
slotTagOf (SSEx _ (SKCoFun _ _ _ _)) = TagTyArr
slotTagOf (SSEq _ _ _) = TagCo
slotTagOf (SSEqR _ _) = TagCo
slotTagOf (SSField _ _) = TagTm
slotTagOf (SSRField _ _ _) = TagTm
slotTagOf (SSPrimField _) = TagPrim

slotTagsOf :: List SSlot -> List SlotTag
slotTagsOf [] = []
slotTagsOf (s : ss) = slotTagOf s : slotTagsOf ss

hasTypeName :: Name -> List TypeMeta -> Bool
hasTypeName _ [] = False
hasTypeName nm (MkTypeMeta tnm _ _ _ : rest) = case sameName nm tnm of
    True -> True
    False -> hasTypeName nm rest

hasConName :: Name -> List ConMeta -> Bool
hasConName _ [] = False
hasConName nm (MkConMeta cnm _ _ _ _ : rest) = case sameName nm cnm of
    True -> True
    False -> hasConName nm rest

data ConsMetaRes = MkConsMetaRes (List Name) (List ConMeta)

collectConsMeta :: Nat -> Nat -> List SCon -> List ConMeta -> ElabResult ConsMetaRes
collectConsMeta _ _ [] cms = ElabOk (MkConsMetaRes [] cms)
collectConsMeta d j (SCon cname slots : cs) cms = case hasConName cname cms of
    True -> ElabErr (ErrDuplicateCon cname)
    False ->
        let entry = MkConMeta cname d j False (slotTagsOf slots)
         in case collectConsMeta d (Succ j) cs (entry : cms) of
                ElabErr err -> ElabErr err
                ElabOk (MkConsMetaRes names cms') -> ElabOk (MkConsMetaRes (cname : names) cms')

collectSigMetaAcc ::
    Nat ->
    List SDecl ->
    List TypeMeta ->
    List ConMeta ->
    ElabResult RawSigTable
collectSigMetaAcc _ [] tms cms = ElabOk (MkRawSigTable tms cms)
collectSigMetaAcc d (SDataDecl tname _ cons : ds) tms cms = case hasTypeName tname tms of
    True -> ElabErr (ErrDuplicateType tname)
    False -> case collectConsMeta d Zero cons cms of
        ElabErr err -> ElabErr err
        ElabOk (MkConsMetaRes cnames cms') ->
            collectSigMetaAcc (Succ d) ds (MkTypeMeta tname d DeclData cnames : tms) cms'
collectSigMetaAcc d (SNewDecl tname _ cname _ : ds) tms cms = case hasTypeName tname tms of
    True -> ElabErr (ErrDuplicateType tname)
    False -> case hasConName cname cms of
        True -> ElabErr (ErrDuplicateCon cname)
        False ->
            collectSigMetaAcc
                (Succ d)
                ds
                (MkTypeMeta tname d DeclNew (cname : []) : tms)
                (MkConMeta cname d Zero True [] : cms)
collectSigMetaAcc d (SFamilyDecl fname _ _ _ : ds) tms cms = case hasTypeName fname tms of
    True -> ElabErr (ErrDuplicateType fname)
    False ->
        collectSigMetaAcc
            (Succ d)
            ds
            (MkTypeMeta fname d DeclFam [] : tms)
            cms

collectSigMeta :: List SDecl -> ElabResult RawSigTable
collectSigMeta decls = collectSigMetaAcc Zero decls [] []

--------------------------------------------------------------------------------
-- Name lookups in RawSigTable, Sig, and Scope (all outside the syntax SCC)
--------------------------------------------------------------------------------

lookupTypeMeta :: Name -> List TypeMeta -> Maybe TypeMeta
lookupTypeMeta _ [] = Nothing
lookupTypeMeta nm (m@(MkTypeMeta tnm _ _ _) : rest) = case sameName nm tnm of
    True -> Just m
    False -> lookupTypeMeta nm rest

lookupTypeByIdx :: Nat -> List TypeMeta -> Maybe TypeMeta
lookupTypeByIdx _ [] = Nothing
lookupTypeByIdx d (m@(MkTypeMeta _ d' _ _) : rest) = case sameNat d d' of
    True -> Just m
    False -> lookupTypeByIdx d rest

lookupConMeta :: Name -> List ConMeta -> Maybe ConMeta
lookupConMeta _ [] = Nothing
lookupConMeta nm (m@(MkConMeta cnm _ _ _ _) : rest) = case sameName nm cnm of
    True -> Just m
    False -> lookupConMeta nm rest

sameNat :: Nat -> Nat -> Bool
sameNat Zero Zero = True
sameNat (Succ a) (Succ b) = sameNat a b
sameNat _ _ = False

lookupDeclAt :: Sig -> Nat -> Maybe Decl
lookupDeclAt [] _ = Nothing
lookupDeclAt (decl : _) Zero = Just decl
lookupDeclAt (_ : ds) (Succ n) = lookupDeclAt ds n

lookupExprAt :: List Expr -> Nat -> Maybe Expr
lookupExprAt [] _ = Nothing
lookupExprAt (e : _) Zero = Just e
lookupExprAt (_ : es) (Succ n) = lookupExprAt es n

data FoundVar = MkFoundVar Nat TransEntry

lookupVarAcc :: Name -> Nat -> Scope -> Maybe FoundVar
lookupVarAcc _ _ [] = Nothing
lookupVarAcc nm idx (MkScopeEntry Nothing _ : rest) = lookupVarAcc nm (Succ idx) rest
lookupVarAcc nm idx (MkScopeEntry (Just x) tr : rest) = case sameName nm x of
    True -> Just (MkFoundVar idx tr)
    False -> lookupVarAcc nm (Succ idx) rest

lookupVar :: Name -> Scope -> Maybe FoundVar
lookupVar nm scope = lookupVarAcc nm Zero scope

lookupTransAt :: Scope -> Nat -> Maybe TransEntry
lookupTransAt [] _ = Nothing
lookupTransAt (MkScopeEntry _ tr : _) Zero = Just tr
lookupTransAt (_ : rest) (Succ n) = lookupTransAt rest n

pushName :: Name -> Scope -> Scope
pushName nm scope = MkScopeEntry (Just nm) NoTrans : scope

pushMaybeName :: Maybe Name -> Scope -> Scope
pushMaybeName mnm scope = MkScopeEntry mnm NoTrans : scope

envPush :: Name -> ResEnv -> ResEnv
envPush nm (MkResEnv sigEnv scope) = MkResEnv sigEnv (pushName nm scope)

envPushMaybe :: Maybe Name -> ResEnv -> ResEnv
envPushMaybe mnm (MkResEnv sigEnv scope) = MkResEnv sigEnv (pushMaybeName mnm scope)

lookupNewtypeDecl :: Name -> RawSigTable -> Maybe Nat
lookupNewtypeDecl nm (MkRawSigTable tms cms) = case lookupTypeMeta nm tms of
    Just (MkTypeMeta _ d DeclNew _) -> Just d
    _ -> case lookupConMeta nm cms of
        Just (MkConMeta _ d _ True _) -> Just d
        _ -> Nothing

lookupFamilyDecl :: Name -> RawSigTable -> Maybe Nat
lookupFamilyDecl nm (MkRawSigTable tms _) = case lookupTypeMeta nm tms of
    Just (MkTypeMeta _ d DeclFam _) -> Just d
    _ -> Nothing

--------------------------------------------------------------------------------
-- Non-recursive helpers for case arm scoping, wrapping, and ordering
--------------------------------------------------------------------------------

data CaseCtx = MkCaseCtx Ty (List Name) (List Con) (List Arg) Ty

data CaseRCtx = MkCaseRCtx Ty Nat Ty (List Ty) (List Name) (List Con)

data ResolvedAlt = MkResolvedAlt Name Expr

data ConSpec = MkConSpec Nat (List Slot)

data VanillaField = MkVanillaField Ty Ty
    deriving (Eq, Show)

findConSpec :: Name -> Nat -> List Name -> List Con -> Maybe ConSpec
findConSpec nm j (c : cs) (MkCon slots : cons) = case sameName nm c of
    True -> Just (MkConSpec j slots)
    False -> findConSpec nm (Succ j) cs cons
findConSpec _ _ _ _ = Nothing

consMaybeVanillaField :: VanillaField -> Maybe (List VanillaField) -> Maybe (List VanillaField)
consMaybeVanillaField _ Nothing = Nothing
consMaybeVanillaField f (Just fs) = Just (f : fs)

extractVanillaFields :: List Slot -> Maybe (List VanillaField)
extractVanillaFields [] = Just []
extractVanillaFields (SField mp f : rest) = consMaybeVanillaField (MkVanillaField mp f) (extractVanillaFields rest)
extractVanillaFields _ = Nothing

-- | Compute the canonical field multiplicities for 'galtTy' from scrutinee multiplicity @q@.
slotFieldPis :: Ty -> List Slot -> List Arg -> List Ty
slotFieldPis _ [] _ = []
slotFieldPis q (SEx _ : slots) env =
    slotFieldPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env)
slotFieldPis q (SEq _ : slots) env =
    slotFieldPis (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env)
slotFieldPis q (SEqR _ : slots) env =
    slotFieldPis (shiftTy Zero q) slots (shiftArgs Zero env)
slotFieldPis q (SSizeOrd _ _ _ _ : slots) env =
    slotFieldPis q slots env
slotFieldPis q (SPrimField _ : slots) env =
    slotFieldPis q slots env
slotFieldPis q (SField fieldPi _ : slots) env =
    caseFieldMult q (substParamsD Zero env fieldPi)
        : slotFieldPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env)

-- | Extend scope for one ordinary case arm and verify binder count matches slots.
extendAltScope :: Name -> List Slot -> Scope -> List Name -> ElabResult Scope
extendAltScope _ [] scope [] = ElabOk scope
extendAltScope cname (_ : slots) scope (b : bs) = extendAltScope cname slots (pushName b scope) bs
extendAltScope cname _ _ _ = ElabErr (ErrAltMismatch cname)

-- | Wrap an already-resolved ordinary case arm body with its telescope binders.
wrapCaseAltBody :: Ty -> List Slot -> List Arg -> Ty -> Expr -> Expr
wrapCaseAltBody _ [] _ _ body = body
wrapCaseAltBody q (SEx k : slots) env r body =
    let k' = substParamsKindD Zero env k
        env' = ArgTy (TVar Zero) : shiftArgs Zero env
     in ETLam ModeP k' (wrapCaseAltBody (shiftTy Zero q) slots env' (shiftTy Zero r) body)
wrapCaseAltBody q (SEq (MkEqn l rt) : slots) env r body =
    let l' = substParamsD Zero env l
        rt' = substParamsD Zero env rt
        env' = ArgCo (CoVar Zero) : shiftArgs Zero env
     in ECoLam l' rt' (wrapCaseAltBody (shiftTy Zero q) slots env' (shiftTy Zero r) body)
wrapCaseAltBody q (SEqR (MkEqn l rt) : slots) env r body =
    let l' = substParamsD Zero env l
        rt' = substParamsD Zero env rt
        env' = shiftArgs Zero env
     in ECoLamR l' rt' (wrapCaseAltBody (shiftTy Zero q) slots env' (shiftTy Zero r) body)
wrapCaseAltBody q (SSizeOrd rel s l rt : slots) env r body =
    let l' = substParamsD Zero env l
        rt' = substParamsD Zero env rt
        p' = sizeOrdPred rel s l' rt'
        env' = shiftArgs Zero env
     in ESizeOrdLam p' (wrapCaseAltBody (shiftTy Zero q) slots env' (shiftTy Zero r) body)
wrapCaseAltBody q (SPrimField p : slots) env r body =
    let env' = shiftArgs Zero env
        argTy = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim p)
     in ELam ModeP TMultMany argTy (wrapCaseAltBody (shiftTy Zero q) slots env' (shiftTy Zero r) body)
wrapCaseAltBody q (SField fieldPi f : slots) env r body =
    let mp' = caseFieldMult q (substParamsD Zero env fieldPi)
        f' = substParamsD Zero env f
        env' = ArgTy (TVar Zero) : shiftArgs Zero env
        q' = shiftTy Zero q
        r' = shiftTy Zero r
        bodyTy = galtTy slots (slotFieldPis q' slots env') env' r'
        inner = wrapCaseAltBody q' slots env' r' body
     in wrapCaseFieldLam (freshFlagTy Zero bodyTy) mp' f' inner

-- | Choose ordinary vs retained field lambda for 'wrapCaseAltBody' without a local guard.
wrapCaseFieldLam :: Bool -> Ty -> Ty -> Expr -> Expr
wrapCaseFieldLam True mp' f' inner = ELam ModeP mp' f' inner
wrapCaseFieldLam False mp' f' inner = ELamR ModeP Required mp' f' inner

-- | Extend scope for one retained case arm and verify field binder count.
extendAltRScope :: Name -> List VanillaField -> Scope -> List Name -> Name -> ElabResult Scope
extendAltRScope _ [] scope [] eqBinder = ElabOk (pushName eqBinder scope)
extendAltRScope cname (_ : fs) scope (b : bs) eqBinder =
    extendAltRScope cname fs (pushName b scope) bs eqBinder
extendAltRScope cname _ _ _ _ = ElabErr (ErrAltMismatch cname)

-- | Wrap an already-resolved retained case arm body with field and refinement binders.
wrapCaseRAltBody :: Ty -> Nat -> Nat -> List VanillaField -> List Arg -> Ty -> List Ty -> List Ty -> Expr -> Expr
wrapCaseRAltBody _ d j [] _ idxTy ts acc body = ECoLam idxTy (TPro d j ts (revTys acc)) body
wrapCaseRAltBody q d j (MkVanillaField fieldPi f : fs) env idxTy ts acc body =
    let mp' = caseFieldMult q (substParamsD Zero env fieldPi)
        f' = substParamsD Zero env f
        env' = ArgTy (TVar Zero) : shiftArgs Zero env
     in ELamR
            ModeP
            Required
            mp'
            f'
            ( wrapCaseRAltBody
                (shiftTy Zero q)
                d
                j
                fs
                env'
                (shiftTy Zero idxTy)
                (shiftTys Zero ts)
                (TVar Zero : shiftTys Zero acc)
                body
            )

memName :: Name -> List Name -> Bool
memName _ [] = False
memName nm (x : xs) = case sameName nm x of
    True -> True
    False -> memName nm xs

checkUniqueResolved :: List Name -> List ResolvedAlt -> ElabResult CheckOk
checkUniqueResolved _ [] = ElabOk CheckOk
checkUniqueResolved seen (MkResolvedAlt nm _ : rest) = case memName nm seen of
    True -> ElabErr (ErrDuplicateAlt nm)
    False -> checkUniqueResolved (nm : seen) rest

findResolvedAlt :: Name -> List ResolvedAlt -> Maybe Expr
findResolvedAlt _ [] = Nothing
findResolvedAlt nm (MkResolvedAlt cname e : rest) = case sameName nm cname of
    True -> Just e
    False -> findResolvedAlt nm rest

orderResolvedAltsAcc :: List Name -> List ResolvedAlt -> ElabResult (List Expr)
orderResolvedAltsAcc [] _ = ElabOk []
orderResolvedAltsAcc (cname : cnames) resolved = case findResolvedAlt cname resolved of
    Nothing -> ElabErr (ErrMissingAlt cname)
    Just e -> case orderResolvedAltsAcc cnames resolved of
        ElabErr err -> ElabErr err
        ElabOk rest -> ElabOk (e : rest)

orderResolvedAlts :: List Name -> List ResolvedAlt -> ElabResult (List Expr)
orderResolvedAlts cnames resolved = case checkUniqueResolved [] resolved of
    ElabErr err -> ElabErr err
    ElabOk CheckOk -> orderResolvedAltsAcc cnames resolved

--------------------------------------------------------------------------------
-- Zero-trust unfolding and Peano-fuel-bounded coercion synthesis (outside SCC)
--------------------------------------------------------------------------------

data EvalStep = MkEvalStep Expr Co

data EvalStepList = MkEvalStepList (List Expr) (List Co) Bool

-- | Build the kernel unfolding coercion for a transparent variable at @Succ eqIdx@.
unfoldAt :: Nat -> Ty -> Expr -> List Expr -> EvalStep
unfoldAt eqIdx _ body0 [] =
    let shiftAmt = Succ (Succ eqIdx)
        body = shiftEN shiftAmt body0
     in MkEvalStep body (CoVar eqIdx)
unfoldAt eqIdx ty0 body0 args =
    let fIdx = Succ eqIdx
        shiftAmt = Succ fIdx
        fTy = shiftTyN shiftAmt ty0
        fBody = shiftEN shiftAmt body0
        fExpr = EVar fIdx
        lhs = applyArgs fExpr args
        unfolded = applyArgs fBody args
        wrap = ELamR ModeP Specified TMultMany fTy (applyArgs (EVar Zero) (shiftEs Zero args))
        co =
            CoTrans
                (CoSym (CoStep (EApp wrap fExpr) lhs))
                (CoTrans (CoCall wrap (CoVar eqIdx : [])) (CoStep (EApp wrap fBody) unfolded))
     in MkEvalStep unfolded co

data AppSpine = MkAppSpine Expr (List Expr)

splitAppSpine :: Expr -> List Expr -> AppSpine
splitAppSpine (EApp f arg) acc = splitAppSpine f (arg : acc)
splitAppSpine hd acc = MkAppSpine hd acc

applyEvidencePure :: Expr -> RArg -> Expr
applyEvidencePure f (RANom co) = ECoApp f co
applyEvidencePure f (RARep rco) = ECoAppR f rco
applyEvidencePure f (RAPhant _ _) = f
applyEvidencePure f (RASizeOrd ev) = ESizeOrdApp f ev
applyEvidencePure f (RASizeSub ev) = ESizeSubApp f ev

applyOrdPure :: List SlotTag -> Expr -> List Ty -> List RArg -> List Expr -> Expr
applyOrdPure [] f _ _ _ = f
applyOrdPure (TagTy : ord) f (x : xs) kos es = applyOrdPure ord (ETApp f x) xs kos es
applyOrdPure (TagTy : _) f [] _ _ = f
applyOrdPure (TagTyK : ord) f (x : xs) kos es = applyOrdPure ord (ETApp f x) xs kos es
applyOrdPure (TagTyK : _) f [] _ _ = f
applyOrdPure (TagTyArr : ord) f (x : xs) kos es = applyOrdPure ord (ETApp f x) xs kos es
applyOrdPure (TagTyArr : _) f [] _ _ = f
applyOrdPure (TagCo : ord) f xs (c : kos) es = applyOrdPure ord (applyEvidencePure f c) xs kos es
applyOrdPure (TagCo : _) f _ [] _ = f
applyOrdPure (TagTm : ord) f xs kos (e : es) = applyOrdPure ord (EApp f e) xs kos es
applyOrdPure (TagTm : _) f _ _ [] = f
applyOrdPure (TagPrim : ord) f xs kos (e : es) = applyOrdPure ord (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
applyOrdPure (TagPrim : _) f _ _ [] = f

stepPureSurface :: Expr -> Maybe Expr
stepPureSurface (EApp (ELam _ _ _ body) arg) = Just (substE Zero (termRepl arg) body)
stepPureSurface (EApp (ELamR _ _ _ _ body) arg) = Just (substE Zero (termRepl arg) body)
stepPureSurface (EApp f arg) = case stepPureSurface f of
    Just f' -> Just (EApp f' arg)
    Nothing -> Nothing
stepPureSurface (ETApp (ETLam _ _ body) t) = Just (substE Zero (typeRepl t) body)
stepPureSurface (ETApp e t) = case stepPureSurface e of
    Just e' -> Just (ETApp e' t)
    Nothing -> Nothing
stepPureSurface (ECoApp (ECoLam _ _ body) co) = Just (substE Zero (coerRepl co) body)
stepPureSurface (ECoApp e co) = case stepPureSurface e of
    Just e' -> Just (ECoApp e' co)
    Nothing -> Nothing
stepPureSurface (ECoAppR (ECoLamR _ _ body) rco) = Just (substE Zero (repRepl rco) body)
stepPureSurface (ECoAppR e rco) = case stepPureSurface e of
    Just e' -> Just (ECoAppR e' rco)
    Nothing -> Nothing
stepPureSurface (ELet _ _ e1 e2) = Just (substE Zero (termRepl e1) e2)
stepPureSurface (EFix a body) = Just (substE Zero (termRepl (EFix a body)) body)
stepPureSurface (ECase _ (ECon _ j _ ord xs kos es) _ alts) = case lookupExprAt alts j of
    Just alt -> Just (applyOrdPure ord alt xs kos es)
    Nothing -> Nothing
stepPureSurface (ECase q scrut r alts) = case stepPureSurface scrut of
    Just scrut' -> Just (ECase q scrut' r alts)
    Nothing -> Nothing
stepPureSurface (ECaseR _ _ (ECon _ j _ ord [] [] es) k _ alts) = case allTagTm ord of
    True -> case lookupExprAt alts j of
        Just alt -> Just (ECoApp (applyArgs alt es) k)
        Nothing -> Nothing
    False -> Nothing
stepPureSurface (ECaseR q i scrut k r alts) = case stepPureSurface scrut of
    Just scrut' -> Just (ECaseR q i scrut' (CoTrans k (CoStep scrut scrut')) r alts)
    Nothing -> Nothing
stepPureSurface (ESubMult e (SMCoRefl _)) = Just e
stepPureSurface _ = Nothing

allTagTm :: List SlotTag -> Bool
allTagTm [] = True
allTagTm (TagTm : rest) = allTagTm rest
allTagTm _ = False

stepWithUnfold :: Scope -> Expr -> Maybe EvalStep
stepWithUnfold scope e = case stepPureSurface e of
    Just e' -> Just (MkEvalStep e' (CoStep e e'))
    Nothing -> case splitAppSpine e [] of
        MkAppSpine (EVar (Succ eqIdx)) args -> case lookupTransAt scope (Succ eqIdx) of
            Just (HasTrans ty0 body0) -> Just (unfoldAt eqIdx ty0 body0 args)
            _ -> Nothing
        _ -> Nothing

chainCo :: Co -> Bool -> Co -> Co
chainCo c1 False _ = c1
chainCo c1 True c2 = CoTrans c1 c2

data EvalStepFlag = MkEvalStepFlag Expr Co Bool

evalCoFlag :: Nat -> Scope -> Expr -> EvalStepFlag
evalCoFlag Zero _ e = MkEvalStepFlag e (CoRefl (reflect e)) False
evalCoFlag (Succ fuel) scope e = case stepWithUnfold scope e of
    Just (MkEvalStep e1 c1) -> case evalCoFlag fuel scope e1 of
        MkEvalStepFlag e2 c2 moved -> MkEvalStepFlag e2 (chainCo c1 moved c2) True
    Nothing -> case e of
        ECon d i ts ord [] [] es -> case allTagTm ord of
            True -> case evalCoList fuel scope es of
                MkEvalStepList es' cs True -> MkEvalStepFlag (ECon d i ts ord [] [] es') (CoPro d i ts cs) True
                MkEvalStepList _ _ False -> MkEvalStepFlag e (CoRefl (reflect e)) False
            False -> MkEvalStepFlag e (CoRefl (reflect e)) False
        _ -> MkEvalStepFlag e (CoRefl (reflect e)) False

evalCoList :: Nat -> Scope -> List Expr -> EvalStepList
evalCoList _ _ [] = MkEvalStepList [] [] False
evalCoList fuel scope (e : es) = case evalCoFlag fuel scope e of
    MkEvalStepFlag e' c moved1 -> case evalCoList fuel scope es of
        MkEvalStepList es' cs moved2 -> MkEvalStepList (e' : es') (c : cs) (orBool moved1 moved2)

orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

evalCo :: Nat -> Scope -> Expr -> EvalStep
evalCo fuel scope e = case evalCoFlag fuel scope e of
    MkEvalStepFlag e' co _ -> MkEvalStep e' co

--------------------------------------------------------------------------------
-- Compact structural syntax resolution SCC (single 2-arg ResEnv + AST node)
--------------------------------------------------------------------------------

matchFlagTy :: MatchFlag -> Ty
matchFlagTy Matchable = TTm (EMatch Matchable)
matchFlagTy Unmatchable = TTm (EMatch Unmatchable)

-- | Partitioned resolved constructor arguments.
data ConArgsRes = MkConArgsRes (List Ty) (List RArg) (List Expr)

resKind :: ResEnv -> SKind -> ElabResult Kind
resKind _ SKType = ElabOk KType
resKind _ (SKUnboxed rep) = ElabOk (KUnboxed rep)
resKind env (SKTy st) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> ElabOk (KTy t)
resKind env (SKFun mf nm sk1 sk2) = case resKind env sk1 of
    ElabErr err -> ElabErr err
    ElabOk k1 -> case resKind (envPush nm env) sk2 of
        ElabErr err -> ElabErr err
        ElabOk k2 -> ElabOk (KFun (matchFlagTy mf) k1 k2)
resKind env (SKFunTy smf nm sk1 sk2) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resKind env sk1 of
        ElabErr err -> ElabErr err
        ElabOk k1 -> case resKind (envPush nm env) sk2 of
            ElabErr err -> ElabErr err
            ElabOk k2 -> ElabOk (KFun mf k1 k2)
resKind env (SKCoFun mnm sl sr sk) = case resTy env sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resTy env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resKind (envPushMaybe mnm env) sk of
            ElabErr err -> ElabErr err
            ElabOk k -> ElabOk (KCoFun l r k)

resTy :: ResEnv -> STy -> ElabResult Ty
resTy (MkResEnv _ scope) (STVar nm) = case lookupVar nm scope of
    Nothing -> ElabErr (ErrUnknownVar nm)
    Just (MkFoundVar idx _) -> ElabOk (TVar idx)
resTy _ STMatchability = ElabOk TMatchability
resTy _ STMultiplicity = ElabOk TMultiplicity
resTy _ STMultOne = ElabOk TMultOne
resTy _ STMultMany = ElabOk TMultMany
resTy env (STMultMul sp sq) = case resTy env sp of
    ElabErr err -> ElabErr err
    ElabOk p -> case resTy env sq of
        ElabErr err -> ElabErr err
        ElabOk q -> ElabOk (TMultMul p q)
resTy (MkResEnv (MkSigEnv (MkRawSigTable tms _) _) _) (STCon nm) = case lookupTypeMeta nm tms of
    Nothing -> ElabErr (ErrUnknownType nm)
    Just (MkTypeMeta _ d _ _) -> ElabOk (TCon d)
resTy env (STApp sf sa) = case resTy env sf of
    ElabErr err -> ElabErr err
    ElabOk f -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> ElabOk (TApp f a)
resTy env (STArr sa sb) = case resTy env sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resTy env sb of
        ElabErr err -> ElabErr err
        ElabOk b -> ElabOk (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany a b)
resTy env (STArrM sa sb) = case resTy env sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resTy env sb of
        ElabErr err -> ElabErr err
        ElabOk b -> ElabOk (TArr ModeP (TTm (EMatch Matchable)) TMultMany a b)
resTy env (STArrFlag smf sa sb) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resTy env sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (TArr ModeP mf TMultMany a b)
resTy env (STArrMult smp sa sb) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resTy env sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (TArr ModeP (TTm (EMatch Unmatchable)) mp a b)
resTy env (STArrFlagMult smf smp sa sb) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resTy env smp of
        ElabErr err -> ElabErr err
        ElabOk mp -> case resTy env sa of
            ElabErr err -> ElabErr err
            ElabOk a -> case resTy env sb of
                ElabErr err -> ElabErr err
                ElabOk b -> ElabOk (TArr ModeP mf mp a b)
resTy env (STAll nm sk sb) = case resKind env sk of
    ElabErr err -> ElabErr err
    ElabOk k -> case resTy (envPush nm env) sb of
        ElabErr err -> ElabErr err
        ElabOk b -> ElabOk (TAll ModeP (TTm (EMatch Unmatchable)) k b)
resTy env (STAllFlag smf nm sk sb) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resKind env sk of
        ElabErr err -> ElabErr err
        ElabOk k -> case resTy (envPush nm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (TAll ModeP mf k b)
resTy env (STPi vis nm sa sb) = case resTy env sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resTy (envPush nm env) sb of
        ElabErr err -> ElabErr err
        ElabOk b -> ElabOk (mkRetFun ModeP vis TMultMany a b)
resTy env (STPiMult vis smp nm sa sb) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resTy (envPush nm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (mkRetFun ModeP vis mp a b)
resTy env (STCoArr mnm sl sr sb) = case resTy env sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resTy env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resTy (envPushMaybe mnm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (TCoArr l r b)
resTy env (STCoArrR mnm sl sr sb) = case resTy env sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resTy env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resTy (envPushMaybe mnm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (TCoArrR l r b)
resTy env (STExists fl nm sk sb) = case resKind env sk of
    ElabErr err -> ElabErr err
    ElabOk k -> case resTy (envPush nm env) sb of
        ElabErr err -> ElabErr err
        ElabOk b -> ElabOk (TExists fl k b)
resTy env@(MkResEnv (MkSigEnv raw _) _) (STFam fname sargs) =
    case lookupFamilyDecl fname raw of
        Nothing -> ElabErr (ErrNotFamily fname)
        Just f -> case resTys env sargs of
            ElabErr err -> ElabErr err
            ElabOk args -> ElabOk (TFam f args)
resTy env (STHidden se) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> ElabOk (THidden e)
resTy env (STCApp sf sco) = case resTy env sf of
    ElabErr err -> ElabErr err
    ElabOk f -> case resCo env sco of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (TCApp f c)
resTy env@(MkResEnv (MkSigEnv (MkRawSigTable _ cms) _) _) (STPro cname sts sfs) =
    case lookupConMeta cname cms of
        Nothing -> ElabErr (ErrUnknownCon cname)
        Just (MkConMeta _ d j isNew _) -> case isNew of
            True -> ElabErr (ErrNotDatatype cname)
            False -> case resTys env sts of
                ElabErr err -> ElabErr err
                ElabOk ts -> case resTys env sfs of
                    ElabErr err -> ElabErr err
                    ElabOk fs -> ElabOk (TPro d j ts fs)
resTy env (STTm se) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> ElabOk (reflect e)
resTy env (STCast st skco) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> case resKCo env skco of
        ElabErr err -> ElabErr err
        ElabOk kco -> ElabOk (TCast t kco)
resTy _ (STPrim p) = ElabOk (TPrim p)
resTy env (STSolo field) = case resTy env field of
    ElabErr err -> ElabErr err
    ElabOk a -> ElabOk (TSolo a)

resTys :: ResEnv -> List STy -> ElabResult (List Ty)
resTys _ [] = ElabOk []
resTys env (t : ts) = case resTy env t of
    ElabErr err -> ElabErr err
    ElabOk t' -> case resTys env ts of
        ElabErr err -> ElabErr err
        ElabOk ts' -> ElabOk (t' : ts')

resKCo :: ResEnv -> SKCo -> ElabResult KCo
resKCo env (SKCoRefl sk) = case resKind env sk of
    ElabErr err -> ElabErr err
    ElabOk k -> ElabOk (KCoRefl k)
resKCo env (SKCoSym sk) = case resKCo env sk of
    ElabErr err -> ElabErr err
    ElabOk k -> ElabOk (KCoSym k)
resKCo env (SKCoTrans sk1 sk2) = case resKCo env sk1 of
    ElabErr err -> ElabErr err
    ElabOk k1 -> case resKCo env sk2 of
        ElabErr err -> ElabErr err
        ElabOk k2 -> ElabOk (KCoTrans k1 k2)
resKCo env (SKCoTy sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (KCoTy c)
resKCo env (SKCoFunK scm knm sk1 sk2) = case resCo env scm of
    ElabErr err -> ElabErr err
    ElabOk cm -> case resKCo env sk1 of
        ElabErr err -> ElabErr err
        ElabOk k1 -> case resKCo (envPush knm env) sk2 of
            ElabErr err -> ElabErr err
            ElabOk k2 -> ElabOk (KCoFunK cm k1 k2)
resKCo env (SKCoCoFun mnm se1 se2 skb) = case resCo env se1 of
    ElabErr err -> ElabErr err
    ElabOk e1 -> case resCo env se2 of
        ElabErr err -> ElabErr err
        ElabOk e2 -> case resKCo (envPushMaybe mnm env) skb of
            ElabErr err -> ElabErr err
            ElabOk kb -> ElabOk (KCoCoFun e1 e2 kb)
resKCo env (SKCoAllDom srco) = case resRCo env srco of
    ElabErr err -> ElabErr err
    ElabOk rco -> ElabOk (KCoAllDom rco)

resCo :: ResEnv -> SCo -> ElabResult Co
resCo (MkResEnv _ scope) (SCoVar nm) = case lookupVar nm scope of
    Nothing -> ElabErr (ErrUnknownVar nm)
    Just (MkFoundVar idx _) -> ElabOk (CoVar idx)
resCo env (SCoRefl st) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> ElabOk (CoRefl t)
resCo env (SCoSym sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoSym c)
resCo env (SCoTrans sc1 sc2) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo env sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (CoTrans c1 c2)
resCo env@(MkResEnv (MkSigEnv (MkRawSigTable tms _) _) _) (SCoCon nm scs) =
    case lookupTypeMeta nm tms of
        Nothing -> ElabErr (ErrUnknownType nm)
        Just (MkTypeMeta _ d _ _) -> case resCos env scs of
            ElabErr err -> ElabErr err
            ElabOk cs -> ElabOk (CoCon d cs)
resCo env@(MkResEnv (MkSigEnv raw _) _) (SCoFamily fname idx sts slhs) =
    case lookupFamilyDecl fname raw of
        Nothing -> ElabErr (ErrNotFamily fname)
        Just f -> case resTys env sts of
            ElabErr err -> ElabErr err
            ElabOk ts -> case resTys env slhs of
                ElabErr err -> ElabErr err
                ElabOk lhs -> ElabOk (CoFamily f idx ts lhs)
resCo env@(MkResEnv (MkSigEnv raw _) _) (SCoFamilyCong fname scs) =
    case lookupFamilyDecl fname raw of
        Nothing -> ElabErr (ErrNotFamily fname)
        Just f -> case resCos env scs of
            ElabErr err -> ElabErr err
            ElabOk cs -> ElabOk (CoFamilyCong f cs)
resCo env@(MkResEnv (MkSigEnv (MkRawSigTable _ cms) _) _) (SCoPro cname sts scs) =
    case lookupConMeta cname cms of
        Nothing -> ElabErr (ErrUnknownCon cname)
        Just (MkConMeta _ d j isNew _) -> case isNew of
            True -> ElabErr (ErrNotDatatype cname)
            False -> case resTys env sts of
                ElabErr err -> ElabErr err
                ElabOk ts -> case resCos env scs of
                    ElabErr err -> ElabErr err
                    ElabOk cs -> ElabOk (CoPro d j ts cs)
resCo env (SCoApp sc1 sc2) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo env sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (CoApp c1 c2)
resCo env (SCoCApp sc0 sc1 sc2) = case resCo env sc0 of
    ElabErr err -> ElabErr err
    ElabOk c0 -> case resCo env sc1 of
        ElabErr err -> ElabErr err
        ElabOk c1 -> case resCo env sc2 of
            ElabErr err -> ElabErr err
            ElabOk c2 -> ElabOk (CoCApp c0 c1 c2)
resCo env (SCoAppL sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoAppL c)
resCo env (SCoAppR sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoAppR c)
resCo env (SCoNth k sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoNth k c)
resCo env (SCoStep se1 se2) = case resExpr env se1 of
    ElabErr err -> ElabErr err
    ElabOk e1 -> case resExpr env se2 of
        ElabErr err -> ElabErr err
        ElabOk e2 -> ElabOk (CoStep e1 e2)
resCo env (SCoCall sf scs) = case resExpr env sf of
    ElabErr err -> ElabErr err
    ElabOk f -> case resCos env scs of
        ElabErr err -> ElabErr err
        ElabOk cs -> ElabOk (CoCall f cs)
resCo env@(MkResEnv (MkSigEnv (MkRawSigTable tms _) _) _) (SCoFunExt nm sl sr sp) =
    case lookupTypeMeta nm tms of
        Nothing -> ElabErr (ErrUnknownType nm)
        Just (MkTypeMeta _ d _ _) -> case resTy env sl of
            ElabErr err -> ElabErr err
            ElabOk l -> case resTy env sr of
                ElabErr err -> ElabErr err
                ElabOk r -> case resExpr env sp of
                    ElabErr err -> ElabErr err
                    ElabOk p -> ElabOk (CoFunExt d l r p)
resCo env (SCoCase scr scs scks) = case resCo env scr of
    ElabErr err -> ElabErr err
    ElabOk cr -> case resCo env scs of
        ElabErr err -> ElabErr err
        ElabOk cs -> case resCos env scks of
            ElabErr err -> ElabErr err
            ElabOk cks -> ElabOk (CoCase TMultMany cr cs cks)
resCo env (SCoCaseMult sq scr scs scks) = case resTy env sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resCo env scr of
        ElabErr err -> ElabErr err
        ElabOk cr -> case resCo env scs of
            ElabErr err -> ElabErr err
            ElabOk cs -> case resCos env scks of
                ElabErr err -> ElabErr err
                ElabOk cks -> ElabOk (CoCase q cr cs cks)
resCo env (SCoCaseR sci sck1 sck2 scr scs scks) = case resCo env sci of
    ElabErr err -> ElabErr err
    ElabOk ci -> case resCo env sck1 of
        ElabErr err -> ElabErr err
        ElabOk ck1 -> case resCo env sck2 of
            ElabErr err -> ElabErr err
            ElabOk ck2 -> case resCo env scr of
                ElabErr err -> ElabErr err
                ElabOk cr -> case resCo env scs of
                    ElabErr err -> ElabErr err
                    ElabOk cs -> case resCos env scks of
                        ElabErr err -> ElabErr err
                        ElabOk cks -> ElabOk (CoCaseR TMultMany ci ck1 ck2 cr cs cks)
resCo env (SCoCaseRMult sq sci sck1 sck2 scr scs scks) = case resTy env sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resCo env sci of
        ElabErr err -> ElabErr err
        ElabOk ci -> case resCo env sck1 of
            ElabErr err -> ElabErr err
            ElabOk ck1 -> case resCo env sck2 of
                ElabErr err -> ElabErr err
                ElabOk ck2 -> case resCo env scr of
                    ElabErr err -> ElabErr err
                    ElabOk cr -> case resCo env scs of
                        ElabErr err -> ElabErr err
                        ElabOk cs -> case resCos env scks of
                            ElabErr err -> ElabErr err
                            ElabOk cks -> ElabOk (CoCaseR q ci ck1 ck2 cr cs cks)
resCo env (SCoFieldR j k sxs skos ses srco) = case resTys env sxs of
    ElabErr err -> ElabErr err
    ElabOk xs -> case resRArgs env skos of
        ElabErr err -> ElabErr err
        ElabOk kos -> case resExprs env ses of
            ElabErr err -> ElabErr err
            ElabOk es -> case resRCo env srco of
                ElabErr err -> ElabErr err
                ElabOk rco -> ElabOk (CoFieldR j k xs kos es rco)
resCo env (SCoCoArrL srco) = case resRCo env srco of
    ElabErr err -> ElabErr err
    ElabOk rco -> ElabOk (CoCoArrL rco)
resCo env (SCoCoArrR srco) = case resRCo env srco of
    ElabErr err -> ElabErr err
    ElabOk rco -> ElabOk (CoCoArrR rco)
resCo env (SCoKindDom skco) = case resKCo env skco of
    ElabErr err -> ElabErr err
    ElabOk kco -> ElabOk (CoKindDom kco)
resCo env (SCoMultMul sc1 sc2) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo env sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (CoMultMul c1 c2)
resCo env (SCoSelMult sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoSelMult c)
resCo env (SCoSelMultR sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (CoSelMultR r)
resCo env (SCoArr sc1 sc2) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo env sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (CoArr ModeP (TTm (EMatch Unmatchable)) (CoRefl TMultMany) c1 c2)
resCo env (SCoArrFlag smf sc1 sc2) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resCo env sc1 of
        ElabErr err -> ElabErr err
        ElabOk c1 -> case resCo env sc2 of
            ElabErr err -> ElabErr err
            ElabOk c2 -> ElabOk (CoArr ModeP mf (CoRefl TMultMany) c1 c2)
resCo env (SCoArrMult scpi sc1 sc2) = case resCo env scpi of
    ElabErr err -> ElabErr err
    ElabOk cpi -> case resCo env sc1 of
        ElabErr err -> ElabErr err
        ElabOk c1 -> case resCo env sc2 of
            ElabErr err -> ElabErr err
            ElabOk c2 -> ElabOk (CoArr ModeP (TTm (EMatch Unmatchable)) cpi c1 c2)
resCo env (SCoArrFlagMult smf scpi sc1 sc2) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resCo env scpi of
        ElabErr err -> ElabErr err
        ElabOk cpi -> case resCo env sc1 of
            ElabErr err -> ElabErr err
            ElabOk c1 -> case resCo env sc2 of
                ElabErr err -> ElabErr err
                ElabOk c2 -> ElabOk (CoArr ModeP mf cpi c1 c2)
resCo env (SCoAll nm sk sc) = case resKind env sk of
    ElabErr err -> ElabErr err
    ElabOk k -> case resCo (envPush nm env) sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (CoAll ModeP (TTm (EMatch Unmatchable)) k c)
resCo env (SCoAllFlag smf nm sk sc) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resKind env sk of
        ElabErr err -> ElabErr err
        ElabOk k -> case resCo (envPush nm env) sc of
            ElabErr err -> ElabErr err
            ElabOk c -> ElabOk (CoAll ModeP mf k c)
resCo env (SCoAllD scm nm skco sc) = case resCo env scm of
    ElabErr err -> ElabErr err
    ElabOk cm -> case resKCo env skco of
        ElabErr err -> ElabErr err
        ElabOk kco -> case resCo (envPush nm env) sc of
            ElabErr err -> ElabErr err
            ElabOk c -> ElabOk (CoAllD ModeP cm kco c)
resCo env (SCoExists fl sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoExists fl c)
resCo env (SCoPi vis nm sa sc) = case resTy env sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resCo (envPush nm env) sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (CoPi ModeP vis vis TMultMany a c)
resCo env (SCoPiVis vl vr nm sa sc) = case resTy env sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resCo (envPush nm env) sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (CoPi ModeP vl vr TMultMany a c)
resCo env (SCoPiMult vl vr smp nm sa sc) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resCo (envPush nm env) sc of
            ElabErr err -> ElabErr err
            ElabOk c -> ElabOk (CoPi ModeP vl vr mp a c)
resCo env (SCoPiD vis nm sc1 sc2) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo (envPush nm env) sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (CoPiD ModeP vis vis (CoRefl TMultMany) c1 c2)
resCo env (SCoPiDVis vl vr nm sc1 sc2) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo (envPush nm env) sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (CoPiD ModeP vl vr (CoRefl TMultMany) c1 c2)
resCo env (SCoPiDMult vl vr scpi nm sc1 sc2) = case resCo env scpi of
    ElabErr err -> ElabErr err
    ElabOk cpi -> case resCo env sc1 of
        ElabErr err -> ElabErr err
        ElabOk c1 -> case resCo (envPush nm env) sc2 of
            ElabErr err -> ElabErr err
            ElabOk c2 -> ElabOk (CoPiD ModeP vl vr cpi c1 c2)
resCo env (SCoCoArr mnm se1 se2 sb) = case resCo env se1 of
    ElabErr err -> ElabErr err
    ElabOk e1 -> case resCo env se2 of
        ElabErr err -> ElabErr err
        ElabOk e2 -> case resCo (envPushMaybe mnm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (CoCoArr e1 e2 b)
resCo env (SCoPiDom sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoPiDom c)
resCo env (SCoDom sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoDom c)
resCo env (SCoCod sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (CoCod c)
resCo env (SCoInst sc1 sc2) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo env sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (CoInst c1 c2)
resCo env (SCoInstR sc1 sc2) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo env sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (CoInstR c1 c2)
resCo env (SCoCoInst sc1 sc2 sc3) = case resCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resCo env sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> case resCo env sc3 of
            ElabErr err -> ElabErr err
            ElabOk c3 -> ElabOk (CoCoInst c1 c2 c3)
resCo env (SCoGRefl st sc) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> case resCo env sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (CoGRefl t c)
resCo env (SCoGReflFun st skco) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> case resKCo env skco of
        ElabErr err -> ElabErr err
        ElabOk kco -> ElabOk (CoGReflFun t kco)
resCo env (SCoLam nm sca scb) = case resCo env sca of
    ElabErr err -> ElabErr err
    ElabOk ca -> case resCo (envPush nm env) scb of
        ElabErr err -> ElabErr err
        ElabOk cb -> ElabOk (CoLam ModeP TMultMany ca cb)
resCo env (SCoLamMult smp nm sca scb) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resCo env sca of
        ElabErr err -> ElabErr err
        ElabOk ca -> case resCo (envPush nm env) scb of
            ElabErr err -> ElabErr err
            ElabOk cb -> ElabOk (CoLam ModeP mp ca cb)
resCo env (SCoLamR vl vr nm sca scb) = case resCo env sca of
    ElabErr err -> ElabErr err
    ElabOk ca -> case resCo (envPush nm env) scb of
        ElabErr err -> ElabErr err
        ElabOk cb -> ElabOk (CoLamR ModeP vl vr TMultMany ca cb)
resCo env (SCoLamRMult vl vr smp nm sca scb) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resCo env sca of
        ElabErr err -> ElabErr err
        ElabOk ca -> case resCo (envPush nm env) scb of
            ElabErr err -> ElabErr err
            ElabOk cb -> ElabOk (CoLamR ModeP vl vr mp ca cb)
resCo env (SCoTLam nm skco scb) = case resKCo env skco of
    ElabErr err -> ElabErr err
    ElabOk kco -> case resCo (envPush nm env) scb of
        ElabErr err -> ElabErr err
        ElabOk cb -> ElabOk (CoTLam ModeP kco cb)
resCo env (SCoCoLam mnm se1 se2 scb) = case resCo env se1 of
    ElabErr err -> ElabErr err
    ElabOk e1 -> case resCo env se2 of
        ElabErr err -> ElabErr err
        ElabOk e2 -> case resCo (envPushMaybe mnm env) scb of
            ElabErr err -> ElabErr err
            ElabOk cb -> ElabOk (CoCoLam e1 e2 cb)
resCo env (SCoFix nm sca scb) = case resCo env sca of
    ElabErr err -> ElabErr err
    ElabOk ca -> case resCo (envPush nm env) scb of
        ElabErr err -> ElabErr err
        ElabOk cb -> ElabOk (CoFix ca cb)
resCo env (SCoLet nm sca sce scb) = case resCo env sca of
    ElabErr err -> ElabErr err
    ElabOk ca -> case resCo env sce of
        ElabErr err -> ElabErr err
        ElabOk ce -> case resCo (envPush nm env) scb of
            ElabErr err -> ElabErr err
            ElabOk cb -> ElabOk (CoLet TMultMany ca ce cb)
resCo env (SCoLetMult smp nm sca sce scb) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resCo env sca of
        ElabErr err -> ElabErr err
        ElabOk ca -> case resCo env sce of
            ElabErr err -> ElabErr err
            ElabOk ce -> case resCo (envPush nm env) scb of
                ElabErr err -> ElabErr err
                ElabOk cb -> ElabOk (CoLet mp ca ce cb)
resCo env (SCoAbsurd sdr sc1 sc2) = case resCo env sdr of
    ElabErr err -> ElabErr err
    ElabOk dr -> case resCo env sc1 of
        ElabErr err -> ElabErr err
        ElabOk c1 -> case resCo env sc2 of
            ElabErr err -> ElabErr err
            ElabOk c2 -> ElabOk (CoAbsurd dr c1 c2)
resCo env@(MkResEnv _ scope) (SCoUnfold nm sargs) = case lookupVar nm scope of
    Nothing -> ElabErr (ErrUnknownVar nm)
    Just (MkFoundVar (Succ eqIdx) (HasTrans ty0 body0)) -> case resExprs env sargs of
        ElabErr err -> ElabErr err
        ElabOk args -> case unfoldAt eqIdx ty0 body0 args of
            MkEvalStep _ co -> ElabOk co
    Just _ -> ElabErr (ErrNotTransparent nm)
resCo env@(MkResEnv _ scope) (SCoEval fuel se) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case evalCo fuel scope e of
        MkEvalStep _ co -> ElabOk co

resCos :: ResEnv -> List SCo -> ElabResult (List Co)
resCos _ [] = ElabOk []
resCos env (c : cs) = case resCo env c of
    ElabErr err -> ElabErr err
    ElabOk c' -> case resCos env cs of
        ElabErr err -> ElabErr err
        ElabOk cs' -> ElabOk (c' : cs')

resRCo :: ResEnv -> SRCo -> ElabResult RCo
resRCo (MkResEnv _ scope) (SRCoVar nm) = case lookupVar nm scope of
    Nothing -> ElabErr (ErrUnknownVar nm)
    Just (MkFoundVar idx _) -> ElabOk (RCoVar idx)
resRCo env (SRCoRefl st) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> ElabOk (RCoRefl t)
resRCo env (SRCoPackPush sl sr se srco) = case resTy env sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resTy env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resExpr env se of
            ElabErr err -> ElabErr err
            ElabOk e -> case resRCo env srco of
                ElabErr err -> ElabErr err
                ElabOk rco -> ElabOk (RCoPackPush l r e rco)
resRCo env (SRCoReplay sl sr se1 se2) = case resTy env sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resTy env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resExpr env se1 of
            ElabErr err -> ElabErr err
            ElabOk e1 -> case resExpr env se2 of
                ElabErr err -> ElabErr err
                ElabOk e2 -> ElabOk (RCoReplay l r e1 e2)
resRCo env (SRCoSym sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoSym r)
resRCo env (SRCoTrans sr1 sr2) = case resRCo env sr1 of
    ElabErr err -> ElabErr err
    ElabOk r1 -> case resRCo env sr2 of
        ElabErr err -> ElabErr err
        ElabOk r2 -> ElabOk (RCoTrans r1 r2)
resRCo env (SRCoSub sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (RCoSub c)
resRCo env@(MkResEnv (MkSigEnv raw _) _) (SRCoNew nm sts) = case lookupNewtypeDecl nm raw of
    Nothing -> ElabErr (ErrNotNewtype nm)
    Just d -> case resTys env sts of
        ElabErr err -> ElabErr err
        ElabOk ts -> ElabOk (RCoNew d ts)
resRCo env@(MkResEnv (MkSigEnv (MkRawSigTable tms _) _) _) (SRCoCon nm sargs) =
    case lookupTypeMeta nm tms of
        Nothing -> ElabErr (ErrUnknownType nm)
        Just (MkTypeMeta _ d _ _) -> case resRArgs env sargs of
            ElabErr err -> ElabErr err
            ElabOk rargs -> ElabOk (RCoCon d rargs)
resRCo env (SRCoApp sr sc) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resCo env sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (RCoApp r c)
resRCo env (SRCoArr sr1 sr2) = case resRCo env sr1 of
    ElabErr err -> ElabErr err
    ElabOk r1 -> case resRCo env sr2 of
        ElabErr err -> ElabErr err
        ElabOk r2 -> ElabOk (RCoArr ModeP (TTm (EMatch Unmatchable)) (CoRefl TMultMany) r1 r2)
resRCo env (SRCoArrFlag smf sr1 sr2) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resRCo env sr1 of
        ElabErr err -> ElabErr err
        ElabOk r1 -> case resRCo env sr2 of
            ElabErr err -> ElabErr err
            ElabOk r2 -> ElabOk (RCoArr ModeP mf (CoRefl TMultMany) r1 r2)
resRCo env (SRCoArrMult scpi sr1 sr2) = case resCo env scpi of
    ElabErr err -> ElabErr err
    ElabOk cpi -> case resRCo env sr1 of
        ElabErr err -> ElabErr err
        ElabOk r1 -> case resRCo env sr2 of
            ElabErr err -> ElabErr err
            ElabOk r2 -> ElabOk (RCoArr ModeP (TTm (EMatch Unmatchable)) cpi r1 r2)
resRCo env (SRCoArrFlagMult smf scpi sr1 sr2) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resCo env scpi of
        ElabErr err -> ElabErr err
        ElabOk cpi -> case resRCo env sr1 of
            ElabErr err -> ElabErr err
            ElabOk r1 -> case resRCo env sr2 of
                ElabErr err -> ElabErr err
                ElabOk r2 -> ElabOk (RCoArr ModeP mf cpi r1 r2)
resRCo env (SRCoAll nm sk sr) = case resKind env sk of
    ElabErr err -> ElabErr err
    ElabOk k -> case resRCo (envPush nm env) sr of
        ElabErr err -> ElabErr err
        ElabOk r -> ElabOk (RCoAll ModeP (TTm (EMatch Unmatchable)) k r)
resRCo env (SRCoAllFlag smf nm sk sr) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resKind env sk of
        ElabErr err -> ElabErr err
        ElabOk k -> case resRCo (envPush nm env) sr of
            ElabErr err -> ElabErr err
            ElabOk r -> ElabOk (RCoAll ModeP mf k r)
resRCo env (SRCoAllD scm nm skco sr) = case resCo env scm of
    ElabErr err -> ElabErr err
    ElabOk cm -> case resKCo env skco of
        ElabErr err -> ElabErr err
        ElabOk kco -> case resRCo (envPush nm env) sr of
            ElabErr err -> ElabErr err
            ElabOk r -> ElabOk (RCoAllD ModeP cm kco r)
resRCo env (SRCoExists fl sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoExists fl r)
resRCo env (SRCoPi vis nm sa sr) = case resTy env sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resRCo (envPush nm env) sr of
        ElabErr err -> ElabErr err
        ElabOk r -> ElabOk (RCoPi ModeP vis vis TMultMany a r)
resRCo env (SRCoPiVis vl vr nm sa sr) = case resTy env sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resRCo (envPush nm env) sr of
        ElabErr err -> ElabErr err
        ElabOk r -> ElabOk (RCoPi ModeP vl vr TMultMany a r)
resRCo env (SRCoPiMult vl vr smp nm sa sr) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resRCo (envPush nm env) sr of
            ElabErr err -> ElabErr err
            ElabOk r -> ElabOk (RCoPi ModeP vl vr mp a r)
resRCo env (SRCoPiD vl vr nm sc sr) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> case resRCo (envPush nm env) sr of
        ElabErr err -> ElabErr err
        ElabOk r -> ElabOk (RCoPiD ModeP vl vr (CoRefl TMultMany) c r)
resRCo env (SRCoPiDMult vl vr scpi nm sc sr) = case resCo env scpi of
    ElabErr err -> ElabErr err
    ElabOk cpi -> case resCo env sc of
        ElabErr err -> ElabErr err
        ElabOk c -> case resRCo (envPush nm env) sr of
            ElabErr err -> ElabErr err
            ElabOk r -> ElabOk (RCoPiD ModeP vl vr cpi c r)
resRCo env (SRCoDom sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoDom r)
resRCo env (SRCoCod sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoCod r)
resRCo env (SRCoInst sr st) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resTy env st of
        ElabErr err -> ElabErr err
        ElabOk t -> ElabOk (RCoInst r t)
resRCo env (SRCoInstK sr st) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resTy env st of
        ElabErr err -> ElabErr err
        ElabOk t -> ElabOk (RCoInstK r t)
resRCo env (SRCoInstArr sr st) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resTy env st of
        ElabErr err -> ElabErr err
        ElabOk t -> ElabOk (RCoInstArr r t)
resRCo env (SRCoPiDom sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoPiDom r)
resRCo env (SRCoSoloField sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoSoloField r)
resRCo env (SRCoFunDom sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoFunDom r)
resRCo env (SRCoFunInst sr se) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resExpr env se of
        ElabErr err -> ElabErr err
        ElabOk e -> ElabOk (RCoFunInst r e)
resRCo env (SRCoInstR sr se) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resExpr env se of
        ElabErr err -> ElabErr err
        ElabOk e -> ElabOk (RCoInstR r e)
resRCo env (SRCoCoInst sr sc) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resCo env sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (RCoCoInst r c)
resRCo env (SRCoRCoArrL sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoRCoArrL r)
resRCo env (SRCoRCoArrR sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RCoRCoArrR r)
resRCo env (SRCoRCoInst sr1 sr2) = case resRCo env sr1 of
    ElabErr err -> ElabErr err
    ElabOk r1 -> case resRCo env sr2 of
        ElabErr err -> ElabErr err
        ElabOk r2 -> ElabOk (RCoRCoInst r1 r2)
resRCo env (SRCoField j k sxs skos ses srco) = case resTys env sxs of
    ElabErr err -> ElabErr err
    ElabOk xs -> case resRArgs env skos of
        ElabErr err -> ElabErr err
        ElabOk kos -> case resExprs env ses of
            ElabErr err -> ElabErr err
            ElabOk es -> case resRCo env srco of
                ElabErr err -> ElabErr err
                ElabOk rco -> ElabOk (RCoField j k xs kos es rco)

resRArg :: ResEnv -> SRArg -> ElabResult RArg
resRArg env (SRANom sc) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> ElabOk (RANom c)
resRArg env (SRARep sr) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> ElabOk (RARep r)
resRArg env (SRAPhant st1 st2) = case resTy env st1 of
    ElabErr err -> ElabErr err
    ElabOk t1 -> case resTy env st2 of
        ElabErr err -> ElabErr err
        ElabOk t2 -> ElabOk (RAPhant t1 t2)

resRArgs :: ResEnv -> List SRArg -> ElabResult (List RArg)
resRArgs _ [] = ElabOk []
resRArgs env (a : as) = case resRArg env a of
    ElabErr err -> ElabErr err
    ElabOk a' -> case resRArgs env as of
        ElabErr err -> ElabErr err
        ElabOk as' -> ElabOk (a' : as')

resSubMultCo :: ResEnv -> SSubMultCo -> ElabResult SubMultCo
resSubMultCo env (SSMCoRefl st) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> ElabOk (SMCoRefl t)
resSubMultCo env (SSMCoOne smf sw sa sb) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resTy env sw of
        ElabErr err -> ElabErr err
        ElabOk w -> case resTy env sa of
            ElabErr err -> ElabErr err
            ElabOk a -> case resTy env sb of
                ElabErr err -> ElabErr err
                ElabOk b -> ElabOk (SMCoOne ModeP mf w a b)
resSubMultCo env (SSMCoArr smf smp sc1 sc2) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resTy env smp of
        ElabErr err -> ElabErr err
        ElabOk mp -> case resSubMultCo env sc1 of
            ElabErr err -> ElabErr err
            ElabOk c1 -> case resSubMultCo env sc2 of
                ElabErr err -> ElabErr err
                ElabOk c2 -> ElabOk (SMCoArr ModeP mf mp c1 c2)
resSubMultCo env (SSMCoAll smf nm sk sc) = case resTy env smf of
    ElabErr err -> ElabErr err
    ElabOk mf -> case resKind env sk of
        ElabErr err -> ElabErr err
        ElabOk k -> case resSubMultCo (envPush nm env) sc of
            ElabErr err -> ElabErr err
            ElabOk c -> ElabOk (SMCoAll ModeP mf k c)
resSubMultCo env (SSMCoPi vis smp nm sa sc) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resSubMultCo (envPush nm env) sc of
            ElabErr err -> ElabErr err
            ElabOk c -> ElabOk (SMCoPi ModeP vis mp a c)
resSubMultCo env (SSMCoTrans sc1 sc2) = case resSubMultCo env sc1 of
    ElabErr err -> ElabErr err
    ElabOk c1 -> case resSubMultCo env sc2 of
        ElabErr err -> ElabErr err
        ElabOk c2 -> ElabOk (SMCoTrans c1 c2)

resConArgs :: ResEnv -> Name -> List SlotTag -> List SConArg -> ElabResult ConArgsRes
resConArgs _ _ [] [] = ElabOk (MkConArgsRes [] [] [])
resConArgs env cname (TagTy : tags) (SArgTy st : args) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> case resConArgs env cname tags args of
        ElabErr err -> ElabErr err
        ElabOk (MkConArgsRes xs kos es) -> ElabOk (MkConArgsRes (t : xs) kos es)
resConArgs env cname (TagTyK : tags) (SArgTy st : args) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> case resConArgs env cname tags args of
        ElabErr err -> ElabErr err
        ElabOk (MkConArgsRes xs kos es) -> ElabOk (MkConArgsRes (t : xs) kos es)
resConArgs env cname (TagTyArr : tags) (SArgTy st : args) = case resTy env st of
    ElabErr err -> ElabErr err
    ElabOk t -> case resConArgs env cname tags args of
        ElabErr err -> ElabErr err
        ElabOk (MkConArgsRes xs kos es) -> ElabOk (MkConArgsRes (t : xs) kos es)
resConArgs env cname (TagCo : tags) (SArgCo sc : args) = case resCo env sc of
    ElabErr err -> ElabErr err
    ElabOk c -> case resConArgs env cname tags args of
        ElabErr err -> ElabErr err
        ElabOk (MkConArgsRes xs kos es) -> ElabOk (MkConArgsRes xs (RANom c : kos) es)
resConArgs env cname (TagCo : tags) (SArgRCo sr : args) = case resRCo env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resConArgs env cname tags args of
        ElabErr err -> ElabErr err
        ElabOk (MkConArgsRes xs kos es) -> ElabOk (MkConArgsRes xs (RARep r : kos) es)
resConArgs env cname (TagTm : tags) (SArgTm se : args) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case resConArgs env cname tags args of
        ElabErr err -> ElabErr err
        ElabOk (MkConArgsRes xs kos es) -> ElabOk (MkConArgsRes xs kos (e : es))
resConArgs env cname (TagPrim : tags) (SArgTm se : args) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case resConArgs env cname tags args of
        ElabErr err -> ElabErr err
        ElabOk (MkConArgsRes xs kos es) -> ElabOk (MkConArgsRes xs kos (e : es))
resConArgs _ cname _ _ = ElabErr (ErrConArgMismatch cname)

resAlts :: ResEnv -> CaseCtx -> List SAlt -> ElabResult (List ResolvedAlt)
resAlts _ _ [] = ElabOk []
resAlts env@(MkResEnv sigEnv scope) ctx@(MkCaseCtx q cnames cs tyEnv resTy') (SAlt cname binders body : rest) =
    case findConSpec cname Zero cnames cs of
        Nothing -> ElabErr (ErrUnknownCon cname)
        Just (MkConSpec _ slots) -> case extendAltScope cname slots scope binders of
            ElabErr err -> ElabErr err
            ElabOk bodyScope -> case resExpr (MkResEnv sigEnv bodyScope) body of
                ElabErr err -> ElabErr err
                ElabOk body' -> case resAlts env ctx rest of
                    ElabErr err -> ElabErr err
                    ElabOk more -> ElabOk (MkResolvedAlt cname (wrapCaseAltBody q slots tyEnv resTy' body') : more)

resAltRs :: ResEnv -> CaseRCtx -> List SAltR -> ElabResult (List ResolvedAlt)
resAltRs _ _ [] = ElabOk []
resAltRs env@(MkResEnv sigEnv scope) ctx@(MkCaseRCtx q d idxTy ts cnames cs) (SAltR cname binders eqBinder body : rest) =
    case findConSpec cname Zero cnames cs of
        Nothing -> ElabErr (ErrUnknownCon cname)
        Just (MkConSpec j slots) -> case extractVanillaFields slots of
            Nothing -> ElabErr (ErrNotVanillaCon cname)
            Just fts -> case extendAltRScope cname fts scope binders eqBinder of
                ElabErr err -> ElabErr err
                ElabOk bodyScope -> case resExpr (MkResEnv sigEnv bodyScope) body of
                    ElabErr err -> ElabErr err
                    ElabOk body' -> case resAltRs env ctx rest of
                        ElabErr err -> ElabErr err
                        ElabOk more ->
                            ElabOk (MkResolvedAlt cname (wrapCaseRAltBody q d j fts (tyArgs (revTys ts)) idxTy ts [] body') : more)

resLitAlts :: ResEnv -> List SLitAlt -> ElabResult (List Expr)
resLitAlts _ [] = ElabOk []
resLitAlts env (SLitAlt _ nm sbody : rest) = case resExpr (envPush nm env) sbody of
    ElabErr err -> ElabErr err
    ElabOk body -> case resLitAlts env rest of
        ElabErr err -> ElabErr err
        ElabOk more -> ElabOk (body : more)

resExpr :: ResEnv -> SExpr -> ElabResult Expr
resExpr (MkResEnv _ scope) (SEVar nm) = case lookupVar nm scope of
    Nothing -> ElabErr (ErrUnknownVar nm)
    Just (MkFoundVar idx _) -> ElabOk (EVar idx)
resExpr _ (SEMatch mf) = ElabOk (EMatch mf)
resExpr _ SEMultOne = ElabOk EMultOne
resExpr _ SEMultMany = ElabOk EMultMany
resExpr env (SEMultMul se1 se2) = case resExpr env se1 of
    ElabErr err -> ElabErr err
    ElabOk e1 -> case resExpr env se2 of
        ElabErr err -> ElabErr err
        ElabOk e2 -> ElabOk (EMultMul e1 e2)
resExpr env (SELam smp nm sa sb) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resExpr (envPush nm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (ELam ModeP mp a b)
resExpr env (SELamR vis smp nm sa sb) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resExpr (envPush nm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (ELamR ModeP vis mp a b)
resExpr env (SESolo field) = case resExpr env field of
    ElabErr err -> ElabErr err
    ElabOk e -> ElabOk (ESolo e)
resExpr env (SECaseSolo producer arm) = case resExpr env producer of
    ElabErr err -> ElabErr err
    ElabOk e -> case resExpr env arm of
        ElabErr err -> ElabErr err
        ElabOk branch -> ElabOk (ECaseSolo e branch)
resExpr env (SEIntAdd width sl sr) = case resExpr env sl of
    ElabErr err -> ElabErr err
    ElabOk left -> case resExpr env sr of
        ElabErr err -> ElabErr err
        ElabOk right -> ElabOk (EIntAdd width left right)
resExpr env (SEApp sf sa) = case resExpr env sf of
    ElabErr err -> ElabErr err
    ElabOk f -> case resExpr env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> ElabOk (EApp f a)
resExpr env (SETLam nm sk sb) = case resKind env sk of
    ElabErr err -> ElabErr err
    ElabOk k -> case resExpr (envPush nm env) sb of
        ElabErr err -> ElabErr err
        ElabOk b -> ElabOk (ETLam ModeP k b)
resExpr env (SETApp se st) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case resTy env st of
        ElabErr err -> ElabErr err
        ElabOk t -> ElabOk (ETApp e t)
resExpr env (SECoLam mnm sl sr sb) = case resTy env sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resTy env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resExpr (envPushMaybe mnm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (ECoLam l r b)
resExpr env (SECoLamR mnm sl sr sb) = case resTy env sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resTy env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resExpr (envPushMaybe mnm env) sb of
            ElabErr err -> ElabErr err
            ElabOk b -> ElabOk (ECoLamR l r b)
resExpr env (SECoApp se sc) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case resCo env sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (ECoApp e c)
resExpr env (SECoAppR se sr) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case resRCo env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> ElabOk (ECoAppR e r)
resExpr env (SECast se sc) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case resCo env sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (ECast e c)
resExpr env (SECastR se sr) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case resRCo env sr of
        ElabErr err -> ElabErr err
        ElabOk r -> ElabOk (ECastR e r)
resExpr env (SESubMult se ssc) = case resExpr env se of
    ElabErr err -> ElabErr err
    ElabOk e -> case resSubMultCo env ssc of
        ElabErr err -> ElabErr err
        ElabOk sc -> ElabOk (ESubMult e sc)
resExpr env@(MkResEnv (MkSigEnv (MkRawSigTable _ cms) _) _) (SECon cname sts sargs) =
    case lookupConMeta cname cms of
        Nothing -> ElabErr (ErrUnknownCon cname)
        Just (MkConMeta _ d j isNew tags) -> case isNew of
            True -> ElabErr (ErrNotDatatype cname)
            False -> case resTys env sts of
                ElabErr err -> ElabErr err
                ElabOk ts -> case resConArgs env cname tags sargs of
                    ElabErr err -> ElabErr err
                    ElabOk (MkConArgsRes xs kos es) -> ElabOk (ECon d j ts tags xs kos es)
resExpr env@(MkResEnv (MkSigEnv raw _) _) (SENewWrap nm sts se) =
    case lookupNewtypeDecl nm raw of
        Nothing -> ElabErr (ErrNotNewtype nm)
        Just d -> case resTys env sts of
            ElabErr err -> ElabErr err
            ElabOk ts -> case resExpr env se of
                ElabErr err -> ElabErr err
                ElabOk e -> ElabOk (ECastR e (RCoSym (RCoNew d ts)))
resExpr env@(MkResEnv (MkSigEnv raw _) _) (SENewUnwrap nm sts se) =
    case lookupNewtypeDecl nm raw of
        Nothing -> ElabErr (ErrNotNewtype nm)
        Just d -> case resTys env sts of
            ElabErr err -> ElabErr err
            ElabOk ts -> case resExpr env se of
                ElabErr err -> ElabErr err
                ElabOk e -> ElabOk (ECastR e (RCoNew d ts))
resExpr env@(MkResEnv (MkSigEnv (MkRawSigTable tms _) sig) _) (SECase sq sscrut sscrutTy sresTy salts) =
    case resTy env sq of
        ElabErr err -> ElabErr err
        ElabOk q -> case resExpr env sscrut of
            ElabErr err -> ElabErr err
            ElabOk scrut -> case resTy env sscrutTy of
                ElabErr err -> ElabErr err
                ElabOk scrutTy -> case resTy env sresTy of
                    ElabErr err -> ElabErr err
                    ElabOk resTy' -> case tConSpine scrutTy of
                        IsConSpine d ts -> case lookupDeclAt sig d of
                            Just (MkDecl _ cs) -> case lookupTypeByIdx d tms of
                                Just (MkTypeMeta _ _ DeclData cnames) ->
                                    case resAlts env (MkCaseCtx q cnames cs (tyArgs (revTys ts)) resTy') salts of
                                        ElabErr err -> ElabErr err
                                        ElabOk resolved -> case orderResolvedAlts cnames resolved of
                                            ElabErr err -> ElabErr err
                                            ElabOk alts -> ElabOk (ECase q scrut resTy' alts)
                                _ -> ElabErr ErrBadCaseScrutTy
                            _ -> ElabErr ErrBadCaseScrutTy
                        _ -> ElabErr ErrBadCaseScrutTy
resExpr env@(MkResEnv (MkSigEnv (MkRawSigTable tms _) sig) _) (SECaseR sq sscrut sscrutTy sresTy salts) =
    case resTy env sq of
        ElabErr err -> ElabErr err
        ElabOk q -> case resExpr env sscrut of
            ElabErr err -> ElabErr err
            ElabOk scrut -> case resTy env sscrutTy of
                ElabErr err -> ElabErr err
                ElabOk scrutTy -> case resTy env sresTy of
                    ElabErr err -> ElabErr err
                    ElabOk resTy' -> case tConSpine scrutTy of
                        IsConSpine d ts -> case lookupDeclAt sig d of
                            Just (MkDecl _ cs) -> case lookupTypeByIdx d tms of
                                Just (MkTypeMeta _ _ DeclData cnames) ->
                                    let idxTy = reflect scrut
                                     in case resAltRs env (MkCaseRCtx q d idxTy ts cnames cs) salts of
                                            ElabErr err -> ElabErr err
                                            ElabOk resolved -> case orderResolvedAlts cnames resolved of
                                                ElabErr err -> ElabErr err
                                                ElabOk alts -> ElabOk (ECaseR q idxTy scrut (CoRefl idxTy) resTy' alts)
                                _ -> ElabErr ErrBadCaseScrutTy
                            _ -> ElabErr ErrBadCaseScrutTy
                        _ -> ElabErr ErrBadCaseScrutTy
resExpr env (SECaseRaw _ sq sscrut sresTy salts) = case resTy env sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resExpr env sscrut of
        ElabErr err -> ElabErr err
        ElabOk scrut -> case resTy env sresTy of
            ElabErr err -> ElabErr err
            ElabOk resTy' -> case resExprs env salts of
                ElabErr err -> ElabErr err
                ElabOk alts -> ElabOk (ECase q scrut resTy' alts)
resExpr env (SECaseRRaw _ sq sidx sscrut sco sresTy salts) = case resTy env sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resTy env sidx of
        ElabErr err -> ElabErr err
        ElabOk idx -> case resExpr env sscrut of
            ElabErr err -> ElabErr err
            ElabOk scrut -> case resCo env sco of
                ElabErr err -> ElabErr err
                ElabOk co -> case resTy env sresTy of
                    ElabErr err -> ElabErr err
                    ElabOk resTy' -> case resExprs env salts of
                        ElabErr err -> ElabErr err
                        ElabOk alts -> ElabOk (ECaseR q idx scrut co resTy' alts)
resExpr env (SECaseMatch sscrut sresTy sm su) = case resExpr env sscrut of
    ElabErr err -> ElabErr err
    ElabOk scrut -> case resTy env sresTy of
        ElabErr err -> ElabErr err
        ElabOk resTy' -> case resExpr env sm of
            ElabErr err -> ElabErr err
            ElabOk m -> case resExpr env su of
                ElabErr err -> ElabErr err
                ElabOk u -> ElabOk (ECaseMatch scrut resTy' m u)
resExpr env (SECaseLit sscrut sresTy slalts defNm sdef) = case resExpr env sscrut of
    ElabErr err -> ElabErr err
    ElabOk scrut -> case resTy env sresTy of
        ElabErr err -> ElabErr err
        ElabOk resTy' -> case resLitAlts env slalts of
            ElabErr err -> ElabErr err
            ElabOk arms -> case resExpr (envPush defNm env) sdef of
                ElabErr err -> ElabErr err
                ElabOk def -> ElabOk (ECaseLit scrut resTy' (litAltKeys slalts) arms def)
resExpr env (SELet smp nm sa se1 se2) = case resTy env smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resTy env sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resExpr env se1 of
            ElabErr err -> ElabErr err
            ElabOk e1 -> case resExpr (envPush nm env) se2 of
                ElabErr err -> ElabErr err
                ElabOk e2 -> ElabOk (ELet mp a e1 e2)
resExpr env (SEFix nm sa se) = case resTy env sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resExpr (envPush nm env) se of
        ElabErr err -> ElabErr err
        ElabOk e -> ElabOk (EFix a e)
resExpr env (SEPack sschema sw se) = case resTy env sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resTy env sw of
        ElabErr err -> ElabErr err
        ElabOk w -> case resExpr env se of
            ElabErr err -> ElabErr err
            ElabOk e -> ElabOk (EPack schema w e)
resExpr env (SEUnpack sq wnm xnm sschema sp sr sbody) = case resTy env sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resTy env sschema of
        ElabErr err -> ElabErr err
        ElabOk schema -> case resExpr env sp of
            ElabErr err -> ElabErr err
            ElabOk p -> case resTy env sr of
                ElabErr err -> ElabErr err
                ElabOk r -> case resExpr (envPush xnm (envPush wnm env)) sbody of
                    ElabErr err -> ElabErr err
                    ElabOk body -> ElabOk (EUnpack q schema p r body)
resExpr env (SEUnpackPack sq wnm xnm sschema sw spayload sbody) = case resTy env sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resTy env sschema of
        ElabErr err -> ElabErr err
        ElabOk schema -> case resTy env sw of
            ElabErr err -> ElabErr err
            ElabOk w -> case resExpr env spayload of
                ElabErr err -> ElabErr err
                ElabOk payload -> case resExpr (envPush xnm (envPush wnm env)) sbody of
                    ElabErr err -> ElabErr err
                    ElabOk body -> ElabOk (EUnpackPack q schema w payload body)
resExpr env (SEUnpackCase wnm sschema spkg sr sarms) = case resTy env sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resExpr env spkg of
        ElabErr err -> ElabErr err
        ElabOk pkg -> case resTy env sr of
            ElabErr err -> ElabErr err
            ElabOk r -> case resExprs (envPush wnm env) sarms of
                ElabErr err -> ElabErr err
                ElabOk arms -> ElabOk (EUnpackCase schema pkg r arms)
resExpr env (SEUnpackNested w1 w2 sschema spkg sr sarms) = case resTy env sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resExpr env spkg of
        ElabErr err -> ElabErr err
        ElabOk pkg -> case resTy env sr of
            ElabErr err -> ElabErr err
            ElabOk r -> case resExprs (envPush w2 (envPush w1 env)) sarms of
                ElabErr err -> ElabErr err
                ElabOk arms -> ElabOk (EUnpackNested schema pkg r arms)
resExpr env (SEPrivateField sschema sorig scur) = case resTy env sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resExpr env sorig of
        ElabErr err -> ElabErr err
        ElabOk orig -> case resExpr env scur of
            ElabErr err -> ElabErr err
            ElabOk cur -> ElabOk (EPrivateField schema orig cur)
resExpr env (SEObservedCase wnm onm sschema sorig scur sr sarms) = case resTy env sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resExpr env sorig of
        ElabErr err -> ElabErr err
        ElabOk orig -> case resExpr env scur of
            ElabErr err -> ElabErr err
            ElabOk cur -> case resTy env sr of
                ElabErr err -> ElabErr err
                ElabOk r -> case resExprs (envPush onm (envPush wnm env)) sarms of
                    ElabErr err -> ElabErr err
                    ElabOk arms -> ElabOk (EObservedCase schema orig cur r arms)
resExpr env (SEObservedField sschema scur sterm) = case resTy env sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resExpr env scur of
        ElabErr err -> ElabErr err
        ElabOk cur -> case resExpr env sterm of
            ElabErr err -> ElabErr err
            ElabOk term -> ElabOk (EObservedField schema cur term)
resExpr env (SEAbsurd sr sc) = case resTy env sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resCo env sc of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (EAbsurd r c)
resExpr _ (SELit lit) = ElabOk (ELit lit)

resExprs :: ResEnv -> List SExpr -> ElabResult (List Expr)
resExprs _ [] = ElabOk []
resExprs env (e : es) = case resExpr env e of
    ElabErr err -> ElabErr err
    ElabOk e' -> case resExprs env es of
        ElabErr err -> ElabErr err
        ElabOk es' -> ElabOk (e' : es')

-- | Resolve a surface kind in scope.
resolveKind :: SigEnv -> Scope -> SKind -> ElabResult Kind
resolveKind sigEnv scope sk = resKind (MkResEnv sigEnv scope) sk

-- | Resolve a surface type in scope.
resolveTy :: SigEnv -> Scope -> STy -> ElabResult Ty
resolveTy sigEnv scope st = resTy (MkResEnv sigEnv scope) st

-- | Resolve a surface kind coercion in scope.
resolveKCo :: SigEnv -> Scope -> SKCo -> ElabResult KCo
resolveKCo sigEnv scope skco = resKCo (MkResEnv sigEnv scope) skco

-- | Resolve a surface nominal coercion in scope.
resolveCo :: SigEnv -> Scope -> SCo -> ElabResult Co
resolveCo sigEnv scope sc = resCo (MkResEnv sigEnv scope) sc

-- | Resolve a surface representational coercion in scope.
resolveRCo :: SigEnv -> Scope -> SRCo -> ElabResult RCo
resolveRCo sigEnv scope sr = resRCo (MkResEnv sigEnv scope) sr

-- | Resolve a surface directed sub-multiplicity coercion in scope.
resolveSubMultCo :: SigEnv -> Scope -> SSubMultCo -> ElabResult SubMultCo
resolveSubMultCo sigEnv scope ssc = resSubMultCo (MkResEnv sigEnv scope) ssc

-- | Resolve a surface expression in scope.
resolveExpr :: SigEnv -> Scope -> SExpr -> ElabResult Expr
resolveExpr sigEnv scope se = resExpr (MkResEnv sigEnv scope) se

--------------------------------------------------------------------------------
-- Pass 2: resolve declarations into Sig (outside the syntax SCC)
--------------------------------------------------------------------------------

data ParamsRes = MkParamsRes (List Kind) Scope

resolveParams :: SigEnv -> Scope -> List SParam -> ElabResult ParamsRes
resolveParams _ scope [] = ElabOk (MkParamsRes [] scope)
resolveParams sigEnv scope (SParam nm sk : ps) = case resolveKind sigEnv scope sk of
    ElabErr err -> ElabErr err
    ElabOk k -> case resolveParams sigEnv (pushName nm scope) ps of
        ElabErr err -> ElabErr err
        ElabOk (MkParamsRes ks scope') -> ElabOk (MkParamsRes (k : ks) scope')

resolveSlots :: SigEnv -> Scope -> List SSlot -> ElabResult (List Slot)
resolveSlots _ _ [] = ElabOk []
resolveSlots sigEnv scope (SSEx nm sk : rest) = case resolveKind sigEnv scope sk of
    ElabErr err -> ElabErr err
    ElabOk k -> case resolveSlots sigEnv (pushName nm scope) rest of
        ElabErr err -> ElabErr err
        ElabOk slots -> ElabOk (SEx k : slots)
resolveSlots sigEnv scope (SSEq mnm sl sr : rest) = case resolveTy sigEnv scope sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resolveTy sigEnv scope sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resolveSlots sigEnv (pushMaybeName mnm scope) rest of
            ElabErr err -> ElabErr err
            ElabOk slots -> ElabOk (SEq (MkEqn l r) : slots)
resolveSlots sigEnv scope (SSEqR sl sr : rest) = case resolveTy sigEnv scope sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resolveTy sigEnv scope sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resolveSlots sigEnv scope rest of
            ElabErr err -> ElabErr err
            ElabOk slots -> ElabOk (SEqR (MkEqn l r) : slots)
resolveSlots sigEnv scope (SSField smp sf : rest) = case resolveTy sigEnv scope smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resolveTy sigEnv scope sf of
        ElabErr err -> ElabErr err
        ElabOk f -> case resolveSlots sigEnv (pushMaybeName Nothing scope) rest of
            ElabErr err -> ElabErr err
            ElabOk slots -> ElabOk (SField mp f : slots)
resolveSlots sigEnv scope (SSRField smp nm sf : rest) = case resolveTy sigEnv scope smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resolveTy sigEnv scope sf of
        ElabErr err -> ElabErr err
        ElabOk f -> case resolveSlots sigEnv (pushName nm scope) rest of
            ElabErr err -> ElabErr err
            ElabOk slots -> ElabOk (SField mp f : slots)
resolveSlots sigEnv scope (SSPrimField p : rest) = case resolveSlots sigEnv scope rest of
    ElabErr err -> ElabErr err
    ElabOk slots -> ElabOk (SPrimField p : slots)

resolveCons :: SigEnv -> Scope -> List SCon -> ElabResult (List Con)
resolveCons _ _ [] = ElabOk []
resolveCons sigEnv scope (SCon _ slots : cs) = case resolveSlots sigEnv scope slots of
    ElabErr err -> ElabErr err
    ElabOk slots' -> case resolveCons sigEnv scope cs of
        ElabErr err -> ElabErr err
        ElabOk cs' -> ElabOk (MkCon slots' : cs')

resolveFamilyPat :: RawSigTable -> SFamilyPat -> ElabResult FamilyPat
resolveFamilyPat _ SFCapture = ElabOk Capture
resolveFamilyPat raw@(MkRawSigTable tms _) (SFCon nm sps) = case lookupTypeMeta nm tms of
    Nothing -> ElabErr (ErrUnknownType nm)
    Just (MkTypeMeta _ d _ _) -> case resolveFamilyPats raw sps of
        ElabErr err -> ElabErr err
        ElabOk ps -> ElabOk (Constructor d ps)
resolveFamilyPat raw@(MkRawSigTable _ cms) (SFPromoted nm sps) = case lookupConMeta nm cms of
    Nothing -> ElabErr (ErrUnknownCon nm)
    Just (MkConMeta _ d j False slots) -> case allTagTm slots of
        True -> case resolveFamilyPats raw sps of
            ElabErr err -> ElabErr err
            -- The kernel checks the promoted pattern with an empty parameter telescope.
            ElabOk ps -> ElabOk (Promoted d j ps)
        False -> ElabErr (ErrNotVanillaCon nm)
    Just _ -> ElabErr (ErrNotDatatype nm)

resolveFamilyPats :: RawSigTable -> List SFamilyPat -> ElabResult (List FamilyPat)
resolveFamilyPats _ [] = ElabOk []
resolveFamilyPats raw (p : ps) = case resolveFamilyPat raw p of
    ElabErr err -> ElabErr err
    ElabOk p' -> case resolveFamilyPats raw ps of
        ElabErr err -> ElabErr err
        ElabOk ps' -> ElabOk (p' : ps')

resolveFamilyRule :: SigEnv -> SFamilyRule -> ElabResult FamilyRule
resolveFamilyRule sigEnv@(MkSigEnv raw _) (SFamilyRule binds sps srhs) =
    case resolveParams sigEnv [] binds of
        ElabErr err -> ElabErr err
        ElabOk (MkParamsRes bks scope) -> case resolveFamilyPats raw sps of
            ElabErr err -> ElabErr err
            ElabOk ps -> case resolveTy sigEnv scope srhs of
                ElabErr err -> ElabErr err
                ElabOk rhs -> ElabOk (MkFamilyRule bks ps rhs)

resolveFamilyRules :: SigEnv -> List SFamilyRule -> ElabResult (List FamilyRule)
resolveFamilyRules _ [] = ElabOk []
resolveFamilyRules sigEnv (r : rs) = case resolveFamilyRule sigEnv r of
    ElabErr err -> ElabErr err
    ElabOk r' -> case resolveFamilyRules sigEnv rs of
        ElabErr err -> ElabErr err
        ElabOk rs' -> ElabOk (r' : rs')

resolveDecl :: SigEnv -> SDecl -> ElabResult Decl
resolveDecl sigEnv (SDataDecl _ params cons) = case resolveParams sigEnv [] params of
    ElabErr err -> ElabErr err
    ElabOk (MkParamsRes ks scope) -> case resolveCons sigEnv scope cons of
        ElabErr err -> ElabErr err
        ElabOk cs -> ElabOk (MkDecl ks cs)
resolveDecl sigEnv (SNewDecl _ params _ repTy) = case resolveParams sigEnv [] params of
    ElabErr err -> ElabErr err
    ElabOk (MkParamsRes ks scope) -> case resolveTy sigEnv scope repTy of
        ElabErr err -> ElabErr err
        ElabOk rep -> ElabOk (MkNewDecl ks rep)
resolveDecl sigEnv (SFamilyDecl _ params mode srules) = case resolveParams sigEnv [] params of
    ElabErr err -> ElabErr err
    ElabOk (MkParamsRes ks _) -> case resolveFamilyRules sigEnv srules of
        ElabErr err -> ElabErr err
        ElabOk rules -> ElabOk (MkFamilyDecl ks mode rules)

resolveDecls :: SigEnv -> List SDecl -> ElabResult Sig
resolveDecls _ [] = ElabOk []
resolveDecls sigEnv (d : ds) = case resolveDecl sigEnv d of
    ElabErr err -> ElabErr err
    ElabOk d' -> case resolveDecls sigEnv ds of
        ElabErr err -> ElabErr err
        ElabOk ds' -> ElabOk (d' : ds')

-- | Resolve a list of surface declarations into a 'SigEnv' carrying 'Sig'.
resolveSig :: List SDecl -> ElabResult SigEnv
resolveSig decls = case collectSigMeta decls of
    ElabErr err -> ElabErr err
    ElabOk raw -> case resolveDecls (MkSigEnv raw []) decls of
        ElabErr err -> ElabErr err
        ElabOk sig -> ElabOk (MkSigEnv raw sig)

--------------------------------------------------------------------------------
-- Top-level module and program resolution
--------------------------------------------------------------------------------

data DefsRes = MkDefsRes (List ResolvedDef) Scope

resolveDefs :: SigEnv -> Scope -> List SDef -> ElabResult DefsRes
resolveDefs _ scope [] = ElabOk (MkDefsRes [] scope)
resolveDefs sigEnv scope (SDefOpaque nm sty se : rest) = case resolveTy sigEnv scope sty of
    ElabErr err -> ElabErr err
    ElabOk ty -> case resolveExpr sigEnv scope se of
        ElabErr err -> ElabErr err
        ElabOk e -> case resolveDefs sigEnv (pushName nm scope) rest of
            ElabErr err -> ElabErr err
            ElabOk (MkDefsRes defs scope') -> ElabOk (MkDefsRes (RDefOpaque nm ty e : defs) scope')
resolveDefs sigEnv scope (SDefTransparent nm eqNm sty se : rest) = case resolveTy sigEnv scope sty of
    ElabErr err -> ElabErr err
    ElabOk ty -> case resolveExpr sigEnv scope se of
        ElabErr err -> ElabErr err
        ElabOk e ->
            let scope1 = MkScopeEntry (Just eqNm) NoTrans : MkScopeEntry (Just nm) (HasTrans ty e) : scope
             in case resolveDefs sigEnv scope1 rest of
                    ElabErr err -> ElabErr err
                    ElabOk (MkDefsRes defs scope') ->
                        ElabOk (MkDefsRes (RDefTransparent nm eqNm ty e : defs) scope')
resolveDefs sigEnv scope (SDefAssumed nm sty : rest) = case resolveTy sigEnv scope sty of
    ElabErr err -> ElabErr err
    ElabOk ty -> case resolveDefs sigEnv (pushName nm scope) rest of
        ElabErr err -> ElabErr err
        ElabOk (MkDefsRes defs scope') -> ElabOk (MkDefsRes (RDefAssumed nm ty : defs) scope')

-- | Resolve a surface module into its signature environment and definition telescope.
resolveModule :: SModule -> ElabResult ResolvedModule
resolveModule (SModule decls defs) = case resolveSig decls of
    ElabErr err -> ElabErr err
    ElabOk sigEnv -> case resolveDefs sigEnv [] defs of
        ElabErr err -> ElabErr err
        ElabOk (MkDefsRes rdefs scope) -> ElabOk (MkResolvedModule sigEnv rdefs scope)

-- | Resolve a closed surface program into its signature environment, definitions, and entry term.
resolveProgram :: SProgram -> ElabResult ResolvedProgram
resolveProgram (SProgram decls defs entry) = case resolveSig decls of
    ElabErr err -> ElabErr err
    ElabOk sigEnv -> case resolveDefs sigEnv [] defs of
        ElabErr err -> ElabErr err
        ElabOk (MkDefsRes rdefs scope) -> case resolveExpr sigEnv scope entry of
            ElabErr err -> ElabErr err
            ElabOk e -> ElabOk (MkResolvedProgram sigEnv rdefs e)

-- | Resolve a closed surface type against an already-resolved signature environment.
resolveClosedTy :: SigEnv -> STy -> ElabResult Ty
resolveClosedTy sigEnv sty = resolveTy sigEnv [] sty
