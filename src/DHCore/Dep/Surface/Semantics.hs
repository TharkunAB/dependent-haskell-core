{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -fmax-pmcheck-models=60 #-}

{- | Direct named operational semantics for Surface Dependent Haskell and
simulation through resolution into the verified kernel.

This module closes the semantic gap between the named-binder surface AST
("DHCore.Dep.Surface.AST") and the de Bruijn Dependent Core kernel
("DHCore.Dep.Syntax", "DHCore.Dep.Step", "DHCore.Dep.EraseThm"):

  1. 'runtimeResolve' projects a surface expression directly to its erased
     de Bruijn runtime term ('RTerm') using only constructor indices and name
     scoping. 'resolveExprWithRuntime' pairs surface-to-Core resolution with a
     machine-checked proof that 'runtimeResolve' equals @Just (eraseTerm e)@.
  2. 'SurfaceStep' defines direct named call-by-name reduction on 'SExpr'
     using capture-avoiding closed substitution ('substSExpr').
  3. 'surfaceStepToRSteps' and 'surfaceStepsToRSteps' prove that every direct
     named surface step simulates as zero or more kernel runtime steps
     ('RStepsTo'), and 'surfaceStepsToCoreSteps' composes with
     'DHCore.Dep.EraseThm.reflectSteps' to obtain a genuine typed Dependent
     Core trace ('StepsTo').
  4. 'elaborateVerifiedSurface' and 'elaborateVerifiedBytes' package raw
     @.dhs@ parsing, sound-by-construction elaboration, and the proved
     multi-step 'RStepsTo' link between 'wrapSurfaceProgram' and
     'closeCheckedDefs'.

See Note [Runtime resolution and named simulation],
Note [Deterministic bridge from wrapped surface definitions to closeCheckedDefs],
and Note [In-kernel parsing and verified elaboration boundary].
-}
module DHCore.Dep.Surface.Semantics (
    -- * Name-only runtime resolution
    NameScope,
    scopeNames (..),
    sigEnvRaw (..),
    sigEnvSig (..),
    rawTypes (..),
    rawCons (..),
    typeMetaIdx (..),
    sTyHeadCon (..),
    slotTagOfSlot (..),
    slotTagsOfSlots (..),
    wrapRuntimeAltBody (..),
    wrapRuntimeAltRBody (..),
    lookupNameIdxAcc (..),
    lookupNameIdx (..),
    extendAltNameScope (..),
    extendAltRNameScope (..),
    RuntimeAlt (..),
    checkUniqueRuntime (..),
    findRuntimeAlt (..),
    consMaybeRTerm (..),
    afterCheckUnique (..),
    orderRuntimeAltsAcc (..),
    orderRuntimeAlts (..),
    mapMaybeRVar (..),
    mapMaybeRLam (..),
    mapMaybeRBox (..),
    mapMaybeRUnbox (..),
    mapMaybeRCoLam (..),
    mapMaybeRCoApp (..),
    mapMaybeRFix (..),
    mapMaybeRApp (..),
    mapMaybeRSolo (..),
    mapMaybeRMultMul (..),
    mapMaybeRLet (..),
    mapMaybeRUnpack (..),
    mapMaybeRCon (..),
    mapMaybeRCaseAlts (..),
    mapMaybeRCase (..),
    mapMaybeRCaseRAlts (..),
    mapMaybeRCaseR (..),
    mapMaybeRCaseRaw (..),
    mapMaybeRCaseRRaw (..),
    mapMaybeRCaseMatch (..),
    mapMaybeRCaseLit (..),
    mapMaybeRUnpackCase (..),
    mapMaybeRUnpackNested (..),
    mapMaybeRObservedCase (..),
    consMaybeRuntimeAlt (..),
    consMaybeRuntimeAltR (..),
    runtimeResolveCon (..),
    runtimeResolveCase (..),
    runtimeResolveCaseDecl (..),
    runtimeResolveCaseR (..),
    runtimeResolveCaseRDecl (..),
    runtimeAltStep (..),
    runtimeAltStep2 (..),
    runtimeAltRStep (..),
    runtimeAltRStep2 (..),
    runtimeAltRStep3 (..),
    runtimeConArgs (..),
    runtimeAlts (..),
    runtimeAltRs (..),
    runtimeExprs (..),
    runtimeLitAlts (..),
    runtimeResolve (..),
    ResolvedExprWithRuntime (..),
    resolveExprWithRuntime,

    -- * Direct named substitution and call-by-name operational semantics
    erasedSurface,
    orBoolS (..),
    shadowedMaybe (..),
    ifSExpr (..),
    ifSExprs (..),
    substSConArg (..),
    substSConArgs (..),
    substSAlts (..),
    substSAltRs (..),
    substSExprs (..),
    substSLitAlts (..),
    substSExpr (..),
    substMaybeSExpr (..),
    substUnder (..),
    appendNames (..),
    substConArgsUnder (..),
    substConArgs (..),
    wrapSurfaceDefs (..),
    wrapSurfaceProgram (..),
    NoPrimTags (..),
    FindSAlt (..),
    FindSAltR (..),
    SurfaceStep (..),
    SurfaceStepsTo,

    -- * Simulation theorems (SurfaceStep -> RStepsTo -> Core StepsTo)
    SurfaceSimR (..),
    SurfaceCoreSim (..),
    rStepsDetToValue,
    surfaceStepToRSteps,
    surfaceStepsToRSteps,
    surfaceStepsToCoreSteps,

    -- * Verified surface and raw-byte elaboration with definition-closing bridge
    VerifiedSurfaceElab (..),
    VerifiedBytesElab (..),
    elaborateVerifiedSurface,
    elaborateVerifiedBytes,
    verifiedSurfaceToCoreSteps,
) where

import DHCore.Dep.Check (
    CheckRoles,
    InferredIn (..),
    checkedRolesOf,
    synthInContext,
    wfSig,
 )
import DHCore.Dep.Env (
    CheckedExt (..),
    TransparentExt (..),
    closeStepDef,
    closeStepTransparent,
    extendCheckedIn,
    extendTransparentIn,
 )
import DHCore.Dep.EraseThm (
    RStep (..),
    RStepsTo,
    RTerm (..),
    RValue (..),
    ReflectSteps (..),
    eraseShift,
    eraseSubst,
    eraseTerm (..),
    eraseTerms (..),
    rApplyOrd (..),
    rStepUnique,
    rValueNoStep,
    reflectSteps,
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
    substRVar (..),
 )
import DHCore.Dep.EraseThm.Runtime (eraseNativeSolo (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftSubstRTerm, substShiftRTerm, substSubstRTerm, substSubstRTerms)
import DHCore.Dep.Fresh (freshFlagTy (..))
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LocalContext (WfCtx (..))
import DHCore.Dep.Prim (Binary (..), PrimLit)
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Is (..), Sig, Slot (..), galtTy (..))
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Surface.AST
import DHCore.Dep.Surface.Elaborate (BytesError (..), BytesResult (..))
import DHCore.Dep.Surface.Parse (ParseResult (..), parseProgram)
import DHCore.Dep.Surface.Resolve
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    Expr (..),
    IntWidth,
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (RCoNew, RCoSym),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    allTagTmLen (..),
    cohEvidence (..),
    matchFlagTag (..),
    reflect (..),
    reflectCon (..),
    reflectConFlag (..),
    revTys (..),
    shiftArgs (..),
    shiftE (..),
    shiftRArg (..),
    shiftTy (..),
    shiftTys (..),
    substE (..),
    substTy (..),
    tConSpine (..),
    tConSpineAcc (..),
    tyArgs (..),
 )
import DHCore.Dep.Typing (Entry (..), HasType, Lookup (..), WfSig)
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.Decision (Void)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..), LTNat)
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), inspect)
import GHC.List (List)

{- Note [Runtime resolution and named simulation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Direct named reduction ('SurfaceStep') substitutes closed surface expressions
in runtime positions without rewriting embedded types or coercion annotations.
After a step, an inner type annotation may still mention an eliminated binder,
so calling full typed 'resolveExpr' on the intermediate surface expression is
unnecessary and overly restrictive.

Instead, 'runtimeResolve' translates a surface expression directly to its
erased de Bruijn 'RTerm' using only constructor metadata and lexical name
scoping ('NameScope'). Three proved facts connect the layers:

  1. 'resolveEraseAgree': whenever 'resolveExpr sigEnv sc se' succeeds with
     @ElabOk e@, 'runtimeResolve sigEnv (scopeNames sc) se' equals
     @Just (eraseTerm e)@.
  2. 'runtimeResolveSubst' and 'runtimeResolveShadowSubst': substituting a
     closed surface term commutes with 'runtimeResolve' and 'substRTerm',
     respecting lexical shadowing and anonymous coercion binders.
  3. 'surfaceStepToRSteps' / 'surfaceStepsToRSteps': every named 'SurfaceStep'
     simulates as zero or more erased 'RStep' transitions. Composing with
     'DHCore.Dep.EraseThm.reflectSteps' yields a typed Dependent Core
     'StepsTo' trace.
-}

{- Note [Deterministic bridge from wrapped surface definitions to closeCheckedDefs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A surface program @SProgram decls defs entry@ binds a telescope of top-level
opaque and transparent definitions before @entry@. 'wrapSurfaceProgram' turns
that telescope into nested surface @let@ bindings (plus a zero-cost nominal
coercion redex for transparent definitions), which 'SurfaceStep' evaluates
directly by 'SSLet' and 'SSCoBeta'.

Meanwhile, 'elaborateOpenProgram' checks each definition into 'CheckedDefs'
and closes @entry@ eagerly with 'closeCheckedDefs'. 'elaborateVerifiedSurface'
tracks the erasure alignment between each surface definition and its
'CheckedDefs' entry, proving that @runtimeResolve sigEnv [] (wrapSurfaceProgram
prog)@ reduces via 'RStepsTo' to @eraseTerm closedE@. Because 'RStep' is
deterministic ('rStepUnique') and values cannot step ('rValueNoStep'),
'rStepsDetToValue' transfers any named surface reduction reaching a runtime
value directly into a reduction starting from @eraseTerm closedE@.
-}

{- Note [In-kernel parsing and verified elaboration boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'DHCore.Dep.Surface.Parse.parseProgram' is a 100%-total in-kernel LL(1)
lexer and recursive-descent parser operating directly on raw bytes
(@List Binary@), so no host parser sits in the trusted computing base.
Because the multi-pass parser branches on intermediate 'ParseResult' values
inside recursive helpers, GHC does not publish a closed 'SourceTable' axiom
for 'parseProgram'. 'elaborateVerifiedBytes' therefore parses raw bytes in the
kernel and packages the resulting @prog :: SProgram@ together with its
machine-checked 'VerifiedSurfaceElab prog' witness.
-}

--------------------------------------------------------------------------------
-- Basic equality and arithmetic helpers
--------------------------------------------------------------------------------

-- | Project the Pass-1 signature tables from a 'SigEnv'.
sigEnvRaw :: SigEnv -> RawSigTable
sigEnvRaw (MkSigEnv raw _) = raw

-- | Project the resolved kernel 'Sig' from a 'SigEnv'.
sigEnvSig :: SigEnv -> Sig
sigEnvSig (MkSigEnv _ sig) = sig

-- | Project the datatype metadata table from 'RawSigTable'.
rawTypes :: RawSigTable -> List TypeMeta
rawTypes (MkRawSigTable tms _) = tms

-- | Project the constructor metadata table from 'RawSigTable'.
rawCons :: RawSigTable -> List ConMeta
rawCons (MkRawSigTable _ cms) = cms

sameBinTrue :: foreach (a :: Binary) (b :: Binary) -> sameBin a b :~: True -> a :~: b
sameBinTrue BZero BZero Refl = Refl
sameBinTrue (B1 a) (B1 b) eq = case sameBinTrue a b eq of Refl -> Refl
sameBinTrue (B2 a) (B2 b) eq = case sameBinTrue a b eq of Refl -> Refl
sameBinTrue BZero (B1 _) eq = case eq of {}
sameBinTrue BZero (B2 _) eq = case eq of {}
sameBinTrue (B1 _) BZero eq = case eq of {}
sameBinTrue (B1 _) (B2 _) eq = case eq of {}
sameBinTrue (B2 _) BZero eq = case eq of {}
sameBinTrue (B2 _) (B1 _) eq = case eq of {}

sameBinListTrue :: foreach (xs :: List Binary) (ys :: List Binary) -> sameBinList xs ys :~: True -> xs :~: ys
sameBinListTrue [] [] Refl = Refl
sameBinListTrue (a : as) (b : bs) eq = case sameBin a b of
    True -> case sameBinTrue a b Refl of
        Refl -> case sameBinListTrue as bs eq of
            Refl -> Refl
    False -> case eq of {}
sameBinListTrue [] (_ : _) eq = case eq of {}
sameBinListTrue (_ : _) [] eq = case eq of {}

sameNameTrue :: foreach (a :: Name) (b :: Name) -> sameName a b :~: True -> a :~: b
sameNameTrue (MkName xs) (MkName ys) eq = case sameBinListTrue xs ys eq of Refl -> Refl

sameBinRefl :: foreach (a :: Binary) -> sameBin a a :~: True
sameBinRefl BZero = Refl
sameBinRefl (B1 a) = sameBinRefl a
sameBinRefl (B2 a) = sameBinRefl a

sameBinListRefl :: foreach (xs :: List Binary) -> sameBinList xs xs :~: True
sameBinListRefl [] = Refl
sameBinListRefl (x : xs) = case sameBinRefl x of Refl -> sameBinListRefl xs

sameNameRefl :: foreach (a :: Name) -> sameName a a :~: True
sameNameRefl (MkName xs) = sameBinListRefl xs

sameBinSym :: foreach (a :: Binary) (b :: Binary) -> sameBin a b :~: sameBin b a
sameBinSym BZero BZero = Refl
sameBinSym BZero (B1 _) = Refl
sameBinSym BZero (B2 _) = Refl
sameBinSym (B1 _) BZero = Refl
sameBinSym (B1 a) (B1 b) = sameBinSym a b
sameBinSym (B1 _) (B2 _) = Refl
sameBinSym (B2 _) BZero = Refl
sameBinSym (B2 _) (B1 _) = Refl
sameBinSym (B2 a) (B2 b) = sameBinSym a b

sameBinListSym :: foreach (xs :: List Binary) (ys :: List Binary) -> sameBinList xs ys :~: sameBinList ys xs
sameBinListSym [] [] = Refl
sameBinListSym [] (_ : _) = Refl
sameBinListSym (_ : _) [] = Refl
sameBinListSym (x : xs) (y : ys) = case sameBinSym x y of
    Refl -> case sameBin x y of
        True -> sameBinListSym xs ys
        False -> Refl

sameNameSym :: foreach (a :: Name) (b :: Name) -> sameName a b :~: sameName b a
sameNameSym (MkName xs) (MkName ys) = sameBinListSym xs ys

sameNatTrue :: foreach (m :: Nat) (n :: Nat) -> sameNat m n :~: True -> m :~: n
sameNatTrue Zero Zero Refl = Refl
sameNatTrue (Succ m) (Succ n) eq = case sameNatTrue m n eq of Refl -> Refl
sameNatTrue Zero (Succ _) eq = case eq of {}
sameNatTrue (Succ _) Zero eq = case eq of {}

addNatS :: Nat -> Nat -> Nat
addNatS Zero n = n
addNatS (Succ m) n = Succ (addNatS m n)

addNatZeroR :: foreach (n :: Nat) -> addNatS n Zero :~: n
addNatZeroR Zero = Refl
addNatZeroR (Succ n) = case addNatZeroR n of Refl -> Refl

addNatSuccR :: foreach (m :: Nat) (n :: Nat) -> addNatS m (Succ n) :~: Succ (addNatS m n)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ m) n = case addNatSuccR m n of Refl -> Refl

shiftVarLt :: foreach (c :: Nat) (k :: Nat) -> LTNat k c -> shiftVar c k :~: k
shiftVarLt Zero _ lt = case lt of {}
shiftVarLt (Succ _) Zero _ = Refl
shiftVarLt (Succ c) (Succ k) (LESucc lt) = case shiftVarLt c k lt of Refl -> Refl

thickEq :: foreach (c :: Nat) -> thick c c :~: Nothing
thickEq Zero = Refl
thickEq (Succ c) = case thickEq c of Refl -> Refl

thickLt :: foreach (c :: Nat) (k :: Nat) -> LTNat k c -> thick c k :~: Just k
thickLt Zero _ lt = case lt of {}
thickLt (Succ _) Zero _ = Refl
thickLt (Succ c) (Succ k) (LESucc lt) = case thickLt c k lt of Refl -> Refl

thickGe :: foreach (c :: Nat) (k :: Nat) -> LE c k -> thick c (Succ k) :~: Just k
thickGe Zero _ LEZero = Refl
thickGe (Succ c) (Succ k) (LESucc le) = case thickGe c k le of Refl -> Refl

leAddR :: foreach (a :: Nat) (b :: Nat) -> LE a (addNatS a b)
leAddR Zero _ = LEZero
leAddR (Succ a) b = LESucc (leAddR a b)

ltAddR :: foreach (a :: Nat) (b :: Nat) (c :: Nat) -> LTNat a b -> LTNat (addNatS c a) (addNatS c b)
ltAddR _ _ Zero lt = lt
ltAddR a b (Succ c) lt = LESucc (ltAddR a b c lt)

--------------------------------------------------------------------------------
-- Name-only scope and runtime resolution
--------------------------------------------------------------------------------

-- | Pure lexical binder stack storing only optional names (forgetting 'TransEntry').
type NameScope = List (Maybe Name)

-- | Project a full resolver 'Scope' to its name-only stack.
scopeNames :: Scope -> NameScope
scopeNames [] = []
scopeNames (MkScopeEntry mnm _ : rest) = mnm : scopeNames rest

lenNameScope :: NameScope -> Nat
lenNameScope [] = Zero
lenNameScope (_ : rest) = Succ (lenNameScope rest)

appendNameScope :: NameScope -> NameScope -> NameScope
appendNameScope [] ys = ys
appendNameScope (x : xs) ys = x : appendNameScope xs ys

appendNameScopeNilR :: foreach (xs :: NameScope) -> appendNameScope xs [] :~: xs
appendNameScopeNilR [] = Refl
appendNameScopeNilR (_ : xs) = case appendNameScopeNilR xs of Refl -> Refl

memNameScope :: Name -> NameScope -> Bool
memNameScope _ [] = False
memNameScope nm (Nothing : rest) = memNameScope nm rest
memNameScope nm (Just x : rest) = case sameName nm x of
    True -> True
    False -> memNameScope nm rest

lookupNameIdxAcc :: Name -> Nat -> NameScope -> Maybe Nat
lookupNameIdxAcc _ _ [] = Nothing
lookupNameIdxAcc nm idx (Nothing : rest) = lookupNameIdxAcc nm (Succ idx) rest
lookupNameIdxAcc nm idx (Just x : rest) = case sameName nm x of
    True -> Just idx
    False -> lookupNameIdxAcc nm (Succ idx) rest

lookupNameIdx :: Name -> NameScope -> Maybe Nat
lookupNameIdx nm sc = lookupNameIdxAcc nm Zero sc

-- | Project the datatype index from an optional 'TypeMeta'.
typeMetaIdx :: Maybe TypeMeta -> Maybe Nat
typeMetaIdx Nothing = Nothing
typeMetaIdx (Just (MkTypeMeta _ d _ _)) = Just d

-- | Head datatype index of a surface type application spine (ignoring type arguments).
sTyHeadCon :: RawSigTable -> STy -> Maybe Nat
sTyHeadCon raw (STCon nm) = typeMetaIdx (lookupTypeMeta nm (rawTypes raw))
sTyHeadCon raw (STApp f _) = sTyHeadCon raw f
sTyHeadCon _ _ = Nothing

-- | Kernel 'SlotTag' of one resolved constructor slot.
slotTagOfSlot :: Slot -> SlotTag
slotTagOfSlot (SEx KType) = TagTy
slotTagOfSlot (SEx (KUnboxed _)) = TagTy
slotTagOfSlot (SEx (KTy _)) = TagTyK
slotTagOfSlot (SEx (KFun _ _ _)) = TagTyArr
slotTagOfSlot (SEx (KCoFun _ _ _)) = TagTyArr
slotTagOfSlot (SEq _) = TagCo
slotTagOfSlot (SEqR _) = TagCo
slotTagOfSlot (SSizeOrd _ _ _ _) = TagCo
slotTagOfSlot (SField _ _) = TagTm
slotTagOfSlot (SPrimField _) = TagPrim

-- | Kernel 'SlotTag' sequence of a resolved constructor slot telescope.
slotTagsOfSlots :: List Slot -> List SlotTag
slotTagsOfSlots [] = []
slotTagsOfSlots (s : ss) = slotTagOfSlot s : slotTagsOfSlots ss

-- | Runtime wrapper mirroring 'eraseTerm' of 'wrapCaseAltBody'.
wrapRuntimeAltBody :: List Slot -> RTerm -> RTerm
wrapRuntimeAltBody [] body = body
wrapRuntimeAltBody (SEx _ : slots) body = RBox (wrapRuntimeAltBody slots body)
wrapRuntimeAltBody (SEq _ : slots) body = RCoLam (wrapRuntimeAltBody slots body)
wrapRuntimeAltBody (SEqR _ : slots) body = RCoLam (wrapRuntimeAltBody slots body)
wrapRuntimeAltBody (SSizeOrd _ _ _ _ : slots) body = RCoLam (wrapRuntimeAltBody slots body)
wrapRuntimeAltBody (SPrimField _ : slots) body = RLam (wrapRuntimeAltBody slots body)
wrapRuntimeAltBody (SField _ _ : slots) body = RLam (wrapRuntimeAltBody slots body)

-- | Runtime wrapper mirroring 'eraseTerm' of 'wrapCaseRAltBody'.
wrapRuntimeAltRBody :: List VanillaField -> RTerm -> RTerm
wrapRuntimeAltRBody [] body = RCoLam body
wrapRuntimeAltRBody (_ : fs) body = RLam (wrapRuntimeAltRBody fs body)

extendAltNameScope :: List Slot -> NameScope -> List Name -> Maybe NameScope
extendAltNameScope [] sc [] = Just sc
extendAltNameScope (_ : slots) sc (b : bs) = extendAltNameScope slots (Just b : sc) bs
extendAltNameScope _ _ _ = Nothing

extendAltRNameScope :: List VanillaField -> NameScope -> List Name -> Name -> Maybe NameScope
extendAltRNameScope [] sc [] eqNm = Just (Just eqNm : sc)
extendAltRNameScope (_ : fs) sc (b : bs) eqNm = extendAltRNameScope fs (Just b : sc) bs eqNm
extendAltRNameScope _ _ _ _ = Nothing

data RuntimeAlt = MkRuntimeAlt Name RTerm

checkUniqueRuntime :: List Name -> List RuntimeAlt -> Maybe CheckOk
checkUniqueRuntime _ [] = Just CheckOk
checkUniqueRuntime seen (MkRuntimeAlt nm _ : rest) = case memName nm seen of
    True -> Nothing
    False -> checkUniqueRuntime (nm : seen) rest

findRuntimeAlt :: Name -> List RuntimeAlt -> Maybe RTerm
findRuntimeAlt _ [] = Nothing
findRuntimeAlt nm (MkRuntimeAlt cname r : rest) = case sameName nm cname of
    True -> Just r
    False -> findRuntimeAlt nm rest

consMaybeRTerm :: Maybe RTerm -> Maybe (List RTerm) -> Maybe (List RTerm)
consMaybeRTerm Nothing _ = Nothing
consMaybeRTerm (Just _) Nothing = Nothing
consMaybeRTerm (Just r) (Just rs) = Just (r : rs)

orderRuntimeAltsAcc :: List Name -> List RuntimeAlt -> Maybe (List RTerm)
orderRuntimeAltsAcc [] _ = Just []
orderRuntimeAltsAcc (cname : cnames) resolved =
    consMaybeRTerm (findRuntimeAlt cname resolved) (orderRuntimeAltsAcc cnames resolved)

afterCheckUnique :: Maybe CheckOk -> List Name -> List RuntimeAlt -> Maybe (List RTerm)
afterCheckUnique Nothing _ _ = Nothing
afterCheckUnique (Just CheckOk) cnames resolved = orderRuntimeAltsAcc cnames resolved

orderRuntimeAlts :: List Name -> List RuntimeAlt -> Maybe (List RTerm)
orderRuntimeAlts cnames resolved = afterCheckUnique (checkUniqueRuntime [] resolved) cnames resolved

mapMaybeRVar :: Maybe Nat -> Maybe RTerm
mapMaybeRVar Nothing = Nothing
mapMaybeRVar (Just idx) = Just (RVar idx)

mapMaybeRLam :: Maybe RTerm -> Maybe RTerm
mapMaybeRLam Nothing = Nothing
mapMaybeRLam (Just b) = Just (RLam b)

mapMaybeRBox :: Maybe RTerm -> Maybe RTerm
mapMaybeRBox Nothing = Nothing
mapMaybeRBox (Just b) = Just (RBox b)

mapMaybeRUnbox :: Maybe RTerm -> Maybe RTerm
mapMaybeRUnbox Nothing = Nothing
mapMaybeRUnbox (Just e) = Just (RUnbox e)

mapMaybeRCoLam :: Maybe RTerm -> Maybe RTerm
mapMaybeRCoLam Nothing = Nothing
mapMaybeRCoLam (Just b) = Just (RCoLam b)

mapMaybeRCoApp :: Maybe RTerm -> Maybe RTerm
mapMaybeRCoApp Nothing = Nothing
mapMaybeRCoApp (Just e) = Just (RCoApp e)

mapMaybeRFix :: Maybe RTerm -> Maybe RTerm
mapMaybeRFix Nothing = Nothing
mapMaybeRFix (Just b) = Just (RFix b)

-- | Build erased addition after both operands resolve in the same scope.
mapMaybeRIntAdd :: IntWidth -> Maybe RTerm -> Maybe RTerm -> Maybe RTerm
mapMaybeRIntAdd _ Nothing _ = Nothing
mapMaybeRIntAdd _ (Just _) Nothing = Nothing
mapMaybeRIntAdd width (Just left) (Just right) = Just (RIntAdd width left right)

-- | Erase a native singleton with the field suspended.
mapMaybeRSolo :: Maybe RTerm -> Maybe RTerm
mapMaybeRSolo Nothing = Nothing
mapMaybeRSolo (Just field) = Just (eraseNativeSolo field)

mapMaybeRApp :: Maybe RTerm -> Maybe RTerm -> Maybe RTerm
mapMaybeRApp Nothing _ = Nothing
mapMaybeRApp (Just _) Nothing = Nothing
mapMaybeRApp (Just f) (Just a) = Just (RApp f a)

mapMaybeRMultMul :: Maybe RTerm -> Maybe RTerm -> Maybe RTerm
mapMaybeRMultMul Nothing _ = Nothing
mapMaybeRMultMul (Just _) Nothing = Nothing
mapMaybeRMultMul (Just p) (Just q) =
    Just (RCon Zero (Succ (Succ (Succ (Succ Zero)))) (TagTm : TagTm : []) (p : q : []))

mapMaybeRLet :: Maybe RTerm -> Maybe RTerm -> Maybe RTerm
mapMaybeRLet Nothing _ = Nothing
mapMaybeRLet (Just _) Nothing = Nothing
mapMaybeRLet (Just e1) (Just e2) = Just (RLet e1 e2)

mapMaybeRUnpack :: Maybe RTerm -> Maybe RTerm -> Maybe RTerm
mapMaybeRUnpack Nothing _ = Nothing
mapMaybeRUnpack (Just _) Nothing = Nothing
mapMaybeRUnpack (Just p) (Just body) = Just (RLet p (substRTerm (Succ Zero) RAbsurd body))

mapMaybeRCon :: Nat -> Nat -> List SlotTag -> Maybe (List RTerm) -> Maybe RTerm
mapMaybeRCon _ _ _ Nothing = Nothing
mapMaybeRCon d j tags (Just es) = Just (RCon d j tags es)

mapMaybeRCaseAlts :: RTerm -> Maybe (List RTerm) -> Maybe RTerm
mapMaybeRCaseAlts _ Nothing = Nothing
mapMaybeRCaseAlts scrut (Just alts) = Just (RCase scrut alts)

mapMaybeRCase :: RTerm -> List Name -> Maybe (List RuntimeAlt) -> Maybe RTerm
mapMaybeRCase _ _ Nothing = Nothing
mapMaybeRCase scrut cnames (Just resolved) = mapMaybeRCaseAlts scrut (orderRuntimeAlts cnames resolved)

mapMaybeRCaseRAlts :: RTerm -> Maybe (List RTerm) -> Maybe RTerm
mapMaybeRCaseRAlts _ Nothing = Nothing
mapMaybeRCaseRAlts scrut (Just alts) = Just (RCaseR scrut alts)

mapMaybeRCaseR :: RTerm -> List Name -> Maybe (List RuntimeAlt) -> Maybe RTerm
mapMaybeRCaseR _ _ Nothing = Nothing
mapMaybeRCaseR scrut cnames (Just resolved) = mapMaybeRCaseRAlts scrut (orderRuntimeAlts cnames resolved)

mapMaybeRCaseRaw :: Maybe RTerm -> Maybe (List RTerm) -> Maybe RTerm
mapMaybeRCaseRaw Nothing _ = Nothing
mapMaybeRCaseRaw (Just _) Nothing = Nothing
mapMaybeRCaseRaw (Just scrut) (Just alts) = Just (RCase scrut alts)

mapMaybeRCaseRRaw :: Maybe RTerm -> Maybe (List RTerm) -> Maybe RTerm
mapMaybeRCaseRRaw Nothing _ = Nothing
mapMaybeRCaseRRaw (Just _) Nothing = Nothing
mapMaybeRCaseRRaw (Just scrut) (Just alts) = Just (RCaseR scrut alts)

mapMaybeRCaseMatch :: Maybe RTerm -> Maybe RTerm -> Maybe RTerm -> Maybe RTerm
mapMaybeRCaseMatch Nothing _ _ = Nothing
mapMaybeRCaseMatch (Just _) Nothing _ = Nothing
mapMaybeRCaseMatch (Just _) (Just _) Nothing = Nothing
mapMaybeRCaseMatch (Just scrut) (Just m) (Just u) = Just (RCase scrut (m : u : []))

mapMaybeRCaseLit :: List PrimLit -> Maybe RTerm -> Maybe (List RTerm) -> Maybe RTerm -> Maybe RTerm
mapMaybeRCaseLit _ Nothing _ _ = Nothing
mapMaybeRCaseLit _ (Just _) Nothing _ = Nothing
mapMaybeRCaseLit _ (Just _) (Just _) Nothing = Nothing
mapMaybeRCaseLit keys (Just scrut) (Just arms) (Just def) = Just (RCaseLit scrut keys arms def)

mapMaybeRUnpackCase :: Maybe RTerm -> Maybe (List RTerm) -> Maybe RTerm
mapMaybeRUnpackCase Nothing _ = Nothing
mapMaybeRUnpackCase (Just _) Nothing = Nothing
mapMaybeRUnpackCase (Just p) (Just arms) = Just (RCase p (substRTerms Zero RAbsurd arms))

mapMaybeRUnpackNested :: Maybe RTerm -> Maybe (List RTerm) -> Maybe RTerm
mapMaybeRUnpackNested Nothing _ = Nothing
mapMaybeRUnpackNested (Just _) Nothing = Nothing
mapMaybeRUnpackNested (Just p) (Just arms) =
    Just (RCase p (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd arms)))

mapMaybeRObservedCase :: Maybe RTerm -> Maybe RTerm -> Maybe (List RTerm) -> Maybe RTerm
mapMaybeRObservedCase Nothing _ _ = Nothing
mapMaybeRObservedCase (Just _) Nothing _ = Nothing
mapMaybeRObservedCase (Just _) (Just _) Nothing = Nothing
mapMaybeRObservedCase (Just orig) (Just cur) (Just arms) =
    Just (RCase cur (substRTerms Zero orig (substRTerms (Succ Zero) RAbsurd arms)))

consMaybeRuntimeAlt :: Name -> List Slot -> Maybe RTerm -> Maybe (List RuntimeAlt) -> Maybe (List RuntimeAlt)
consMaybeRuntimeAlt _ _ Nothing _ = Nothing
consMaybeRuntimeAlt _ _ (Just _) Nothing = Nothing
consMaybeRuntimeAlt cname slots (Just bodyR) (Just more) =
    Just (MkRuntimeAlt cname (wrapRuntimeAltBody slots bodyR) : more)

consMaybeRuntimeAltR :: Name -> List VanillaField -> Maybe RTerm -> Maybe (List RuntimeAlt) -> Maybe (List RuntimeAlt)
consMaybeRuntimeAltR _ _ Nothing _ = Nothing
consMaybeRuntimeAltR _ _ (Just _) Nothing = Nothing
consMaybeRuntimeAltR cname fts (Just bodyR) (Just more) =
    Just (MkRuntimeAlt cname (wrapRuntimeAltRBody fts bodyR) : more)

runtimeResolveCon :: SigEnv -> NameScope -> List SConArg -> Maybe ConMeta -> Maybe RTerm
runtimeResolveCon _ _ _ Nothing = Nothing
runtimeResolveCon _ _ _ (Just (MkConMeta _ _ _ True _)) = Nothing
runtimeResolveCon sigEnv sc sargs (Just (MkConMeta _ d j False tags)) =
    mapMaybeRCon (Succ d) j tags (runtimeConArgs sigEnv sc tags sargs)

runtimeResolveCaseDecl :: SigEnv -> NameScope -> RTerm -> Maybe Decl -> Maybe TypeMeta -> List SAlt -> Maybe RTerm
runtimeResolveCaseDecl _ _ _ Nothing _ _ = Nothing
runtimeResolveCaseDecl _ _ _ (Just (MkNewDecl _ _)) _ _ = Nothing
runtimeResolveCaseDecl _ _ _ (Just (MkFamilyDecl _ _ _)) _ _ = Nothing
runtimeResolveCaseDecl _ _ _ (Just (MkCoDecl _ _)) _ _ = Nothing
runtimeResolveCaseDecl _ _ _ (Just (MkDecl _ _)) Nothing _ = Nothing
runtimeResolveCaseDecl _ _ _ (Just (MkDecl _ _)) (Just (MkTypeMeta _ _ DeclNew _)) _ = Nothing
runtimeResolveCaseDecl _ _ _ (Just (MkDecl _ _)) (Just (MkTypeMeta _ _ DeclFam _)) _ = Nothing
runtimeResolveCaseDecl sigEnv sc scrut (Just (MkDecl _ cs)) (Just (MkTypeMeta _ _ DeclData cnames)) salts =
    mapMaybeRCase scrut cnames (runtimeAlts sigEnv sc cnames cs salts)

runtimeResolveCase :: SigEnv -> NameScope -> Maybe RTerm -> Maybe Nat -> List SAlt -> Maybe RTerm
runtimeResolveCase _ _ Nothing _ _ = Nothing
runtimeResolveCase _ _ (Just _) Nothing _ = Nothing
runtimeResolveCase sigEnv sc (Just scrut) (Just d) salts =
    runtimeResolveCaseDecl
        sigEnv
        sc
        scrut
        (lookupDeclAt (sigEnvSig sigEnv) d)
        (lookupTypeByIdx d (rawTypes (sigEnvRaw sigEnv)))
        salts

runtimeResolveCaseRDecl :: SigEnv -> NameScope -> RTerm -> Maybe Decl -> Maybe TypeMeta -> List SAltR -> Maybe RTerm
runtimeResolveCaseRDecl _ _ _ Nothing _ _ = Nothing
runtimeResolveCaseRDecl _ _ _ (Just (MkNewDecl _ _)) _ _ = Nothing
runtimeResolveCaseRDecl _ _ _ (Just (MkFamilyDecl _ _ _)) _ _ = Nothing
runtimeResolveCaseRDecl _ _ _ (Just (MkCoDecl _ _)) _ _ = Nothing
runtimeResolveCaseRDecl _ _ _ (Just (MkDecl _ _)) Nothing _ = Nothing
runtimeResolveCaseRDecl _ _ _ (Just (MkDecl _ _)) (Just (MkTypeMeta _ _ DeclNew _)) _ = Nothing
runtimeResolveCaseRDecl _ _ _ (Just (MkDecl _ _)) (Just (MkTypeMeta _ _ DeclFam _)) _ = Nothing
runtimeResolveCaseRDecl sigEnv sc scrut (Just (MkDecl _ cs)) (Just (MkTypeMeta _ _ DeclData cnames)) salts =
    mapMaybeRCaseR scrut cnames (runtimeAltRs sigEnv sc cnames cs salts)

runtimeResolveCaseR :: SigEnv -> NameScope -> Maybe RTerm -> Maybe Nat -> List SAltR -> Maybe RTerm
runtimeResolveCaseR _ _ Nothing _ _ = Nothing
runtimeResolveCaseR _ _ (Just _) Nothing _ = Nothing
runtimeResolveCaseR sigEnv sc (Just scrut) (Just d) salts =
    runtimeResolveCaseRDecl
        sigEnv
        sc
        scrut
        (lookupDeclAt (sigEnvSig sigEnv) d)
        (lookupTypeByIdx d (rawTypes (sigEnvRaw sigEnv)))
        salts

runtimeAltStep2 ::
    SigEnv ->
    NameScope ->
    List Name ->
    List Con ->
    Name ->
    List Slot ->
    SExpr ->
    List SAlt ->
    Maybe NameScope ->
    Maybe (List RuntimeAlt)
runtimeAltStep2 _ _ _ _ _ _ _ _ Nothing = Nothing
runtimeAltStep2 sigEnv sc cnames cs cname slots body rest (Just bodySc) =
    consMaybeRuntimeAlt cname slots (runtimeResolve sigEnv bodySc body) (runtimeAlts sigEnv sc cnames cs rest)

runtimeAltStep ::
    SigEnv ->
    NameScope ->
    List Name ->
    List Con ->
    Name ->
    List Name ->
    SExpr ->
    List SAlt ->
    Maybe ConSpec ->
    Maybe (List RuntimeAlt)
runtimeAltStep _ _ _ _ _ _ _ _ Nothing = Nothing
runtimeAltStep sigEnv sc cnames cs cname binders body rest (Just (MkConSpec _ slots)) =
    runtimeAltStep2 sigEnv sc cnames cs cname slots body rest (extendAltNameScope slots sc binders)

runtimeAltRStep3 ::
    SigEnv ->
    NameScope ->
    List Name ->
    List Con ->
    Name ->
    List VanillaField ->
    SExpr ->
    List SAltR ->
    Maybe NameScope ->
    Maybe (List RuntimeAlt)
runtimeAltRStep3 _ _ _ _ _ _ _ _ Nothing = Nothing
runtimeAltRStep3 sigEnv sc cnames cs cname fts body rest (Just bodySc) =
    consMaybeRuntimeAltR cname fts (runtimeResolve sigEnv bodySc body) (runtimeAltRs sigEnv sc cnames cs rest)

runtimeAltRStep2 ::
    SigEnv ->
    NameScope ->
    List Name ->
    List Con ->
    Name ->
    List Name ->
    Name ->
    SExpr ->
    List SAltR ->
    Maybe (List VanillaField) ->
    Maybe (List RuntimeAlt)
runtimeAltRStep2 _ _ _ _ _ _ _ _ _ Nothing = Nothing
runtimeAltRStep2 sigEnv sc cnames cs cname binders eqNm body rest (Just fts) =
    runtimeAltRStep3 sigEnv sc cnames cs cname fts body rest (extendAltRNameScope fts sc binders eqNm)

runtimeAltRStep ::
    SigEnv ->
    NameScope ->
    List Name ->
    List Con ->
    Name ->
    List Name ->
    Name ->
    SExpr ->
    List SAltR ->
    Maybe ConSpec ->
    Maybe (List RuntimeAlt)
runtimeAltRStep _ _ _ _ _ _ _ _ _ Nothing = Nothing
runtimeAltRStep sigEnv sc cnames cs cname binders eqNm body rest (Just (MkConSpec _ slots)) =
    runtimeAltRStep2 sigEnv sc cnames cs cname binders eqNm body rest (extractVanillaFields slots)

runtimeConArgs :: SigEnv -> NameScope -> List SlotTag -> List SConArg -> Maybe (List RTerm)
runtimeConArgs _ _ [] [] = Just []
runtimeConArgs sigEnv sc (TagTy : tags) (SArgTy _ : args) = runtimeConArgs sigEnv sc tags args
runtimeConArgs sigEnv sc (TagTyK : tags) (SArgTy _ : args) = runtimeConArgs sigEnv sc tags args
runtimeConArgs sigEnv sc (TagTyArr : tags) (SArgTy _ : args) = runtimeConArgs sigEnv sc tags args
runtimeConArgs sigEnv sc (TagCo : tags) (SArgCo _ : args) = runtimeConArgs sigEnv sc tags args
runtimeConArgs sigEnv sc (TagCo : tags) (SArgRCo _ : args) = runtimeConArgs sigEnv sc tags args
runtimeConArgs sigEnv sc (TagTm : tags) (SArgTm se : args) =
    consMaybeRTerm (runtimeResolve sigEnv sc se) (runtimeConArgs sigEnv sc tags args)
runtimeConArgs sigEnv sc (TagPrim : tags) (SArgTm se : args) =
    consMaybeRTerm (runtimeResolve sigEnv sc se) (runtimeConArgs sigEnv sc tags args)
runtimeConArgs _ _ _ _ = Nothing

runtimeAlts :: SigEnv -> NameScope -> List Name -> List Con -> List SAlt -> Maybe (List RuntimeAlt)
runtimeAlts _ _ _ _ [] = Just []
runtimeAlts sigEnv sc cnames cs (SAlt cname binders body : rest) =
    runtimeAltStep sigEnv sc cnames cs cname binders body rest (findConSpec cname Zero cnames cs)

runtimeAltRs :: SigEnv -> NameScope -> List Name -> List Con -> List SAltR -> Maybe (List RuntimeAlt)
runtimeAltRs _ _ _ _ [] = Just []
runtimeAltRs sigEnv sc cnames cs (SAltR cname binders eqNm body : rest) =
    runtimeAltRStep sigEnv sc cnames cs cname binders eqNm body rest (findConSpec cname Zero cnames cs)

runtimeExprs :: SigEnv -> NameScope -> List SExpr -> Maybe (List RTerm)
runtimeExprs _ _ [] = Just []
runtimeExprs sigEnv sc (e : es) = consMaybeRTerm (runtimeResolve sigEnv sc e) (runtimeExprs sigEnv sc es)

runtimeLitAlts :: SigEnv -> NameScope -> List SLitAlt -> Maybe (List RTerm)
runtimeLitAlts _ _ [] = Just []
runtimeLitAlts sigEnv sc (SLitAlt _ nm body : rest) =
    consMaybeRTerm (runtimeResolve sigEnv (Just nm : sc) body) (runtimeLitAlts sigEnv sc rest)

{- | Resolve a surface expression directly to its type-erased runtime term
('RTerm') using only constructor metadata and lexical binder names.
See Note [Runtime resolution and named simulation].
-}
runtimeResolve :: SigEnv -> NameScope -> SExpr -> Maybe RTerm
runtimeResolve _ sc (SEVar nm) = mapMaybeRVar (lookupNameIdx nm sc)
runtimeResolve _ _ (SEMatch mf) = Just (RCon Zero (matchFlagTag mf) [] [])
runtimeResolve _ _ SEMultOne = Just (RCon Zero (Succ (Succ Zero)) [] [])
runtimeResolve _ _ SEMultMany = Just (RCon Zero (Succ (Succ (Succ Zero))) [] [])
runtimeResolve sigEnv sc (SEMultMul se1 se2) = mapMaybeRMultMul (runtimeResolve sigEnv sc se1) (runtimeResolve sigEnv sc se2)
runtimeResolve sigEnv sc (SELam _ nm _ sb) = mapMaybeRLam (runtimeResolve sigEnv (Just nm : sc) sb)
runtimeResolve sigEnv sc (SELamR _ _ nm _ sb) = mapMaybeRLam (runtimeResolve sigEnv (Just nm : sc) sb)
runtimeResolve sigEnv sc (SEIntAdd width left right) =
    mapMaybeRIntAdd width (runtimeResolve sigEnv sc left) (runtimeResolve sigEnv sc right)
runtimeResolve sigEnv sc (SESolo field) = mapMaybeRSolo (runtimeResolve sigEnv sc field)
runtimeResolve sigEnv sc (SECaseSolo producer arm) =
    mapMaybeRApp (runtimeResolve sigEnv sc producer) (runtimeResolve sigEnv sc arm)
runtimeResolve sigEnv sc (SEApp sf sa) = mapMaybeRApp (runtimeResolve sigEnv sc sf) (runtimeResolve sigEnv sc sa)
runtimeResolve sigEnv sc (SETLam nm _ sb) = mapMaybeRBox (runtimeResolve sigEnv (Just nm : sc) sb)
runtimeResolve sigEnv sc (SETApp se _) = mapMaybeRUnbox (runtimeResolve sigEnv sc se)
runtimeResolve sigEnv sc (SECoLam mnm _ _ sb) = mapMaybeRCoLam (runtimeResolve sigEnv (mnm : sc) sb)
runtimeResolve sigEnv sc (SECoLamR mnm _ _ sb) = mapMaybeRCoLam (runtimeResolve sigEnv (mnm : sc) sb)
runtimeResolve sigEnv sc (SECoApp se _) = mapMaybeRCoApp (runtimeResolve sigEnv sc se)
runtimeResolve sigEnv sc (SECoAppR se _) = mapMaybeRCoApp (runtimeResolve sigEnv sc se)
runtimeResolve sigEnv sc (SECast se _) = runtimeResolve sigEnv sc se
runtimeResolve sigEnv sc (SECastR se _) = runtimeResolve sigEnv sc se
runtimeResolve sigEnv sc (SESubMult se _) = runtimeResolve sigEnv sc se
runtimeResolve sigEnv sc (SECon cname _ sargs) =
    runtimeResolveCon sigEnv sc sargs (lookupConMeta cname (rawCons (sigEnvRaw sigEnv)))
runtimeResolve sigEnv sc (SENewWrap _ _ se) = runtimeResolve sigEnv sc se
runtimeResolve sigEnv sc (SENewUnwrap _ _ se) = runtimeResolve sigEnv sc se
runtimeResolve sigEnv sc (SECase _ sscrut sscrutTy _ salts) =
    runtimeResolveCase
        sigEnv
        sc
        (runtimeResolve sigEnv sc sscrut)
        (sTyHeadCon (sigEnvRaw sigEnv) sscrutTy)
        salts
runtimeResolve sigEnv sc (SECaseR _ sscrut sscrutTy _ salts) =
    runtimeResolveCaseR
        sigEnv
        sc
        (runtimeResolve sigEnv sc sscrut)
        (sTyHeadCon (sigEnvRaw sigEnv) sscrutTy)
        salts
runtimeResolve sigEnv sc (SECaseRaw _ _ sscrut _ salts) =
    mapMaybeRCaseRaw (runtimeResolve sigEnv sc sscrut) (runtimeExprs sigEnv sc salts)
runtimeResolve sigEnv sc (SECaseRRaw _ _ _ sscrut _ _ salts) =
    mapMaybeRCaseRRaw (runtimeResolve sigEnv sc sscrut) (runtimeExprs sigEnv sc salts)
runtimeResolve sigEnv sc (SECaseMatch sscrut _ sm su) =
    mapMaybeRCaseMatch (runtimeResolve sigEnv sc sscrut) (runtimeResolve sigEnv sc sm) (runtimeResolve sigEnv sc su)
runtimeResolve sigEnv sc (SECaseLit sscrut _ slalts defNm sdef) =
    mapMaybeRCaseLit
        (litAltKeys slalts)
        (runtimeResolve sigEnv sc sscrut)
        (runtimeLitAlts sigEnv sc slalts)
        (runtimeResolve sigEnv (Just defNm : sc) sdef)
runtimeResolve sigEnv sc (SELet _ nm _ se1 se2) =
    mapMaybeRLet (runtimeResolve sigEnv sc se1) (runtimeResolve sigEnv (Just nm : sc) se2)
runtimeResolve sigEnv sc (SEFix nm _ sb) = mapMaybeRFix (runtimeResolve sigEnv (Just nm : sc) sb)
runtimeResolve sigEnv sc (SEPack _ _ se) = runtimeResolve sigEnv sc se
runtimeResolve sigEnv sc (SEUnpack _ wnm xnm _ sp _ sbody) =
    mapMaybeRUnpack (runtimeResolve sigEnv sc sp) (runtimeResolve sigEnv (Just xnm : Just wnm : sc) sbody)
runtimeResolve sigEnv sc (SEUnpackPack _ wnm xnm _ _ spayload sbody) =
    mapMaybeRUnpack (runtimeResolve sigEnv sc spayload) (runtimeResolve sigEnv (Just xnm : Just wnm : sc) sbody)
runtimeResolve sigEnv sc (SEUnpackCase wnm _ spkg _ sarms) =
    mapMaybeRUnpackCase (runtimeResolve sigEnv sc spkg) (runtimeExprs sigEnv (Just wnm : sc) sarms)
runtimeResolve sigEnv sc (SEUnpackNested w1 w2 _ spkg _ sarms) =
    mapMaybeRUnpackNested (runtimeResolve sigEnv sc spkg) (runtimeExprs sigEnv (Just w2 : Just w1 : sc) sarms)
runtimeResolve sigEnv sc (SEPrivateField _ _ scur) = runtimeResolve sigEnv sc scur
runtimeResolve sigEnv sc (SEObservedCase wnm onm _ sorig scur _ sarms) =
    mapMaybeRObservedCase
        (runtimeResolve sigEnv sc sorig)
        (runtimeResolve sigEnv sc scur)
        (runtimeExprs sigEnv (Just onm : Just wnm : sc) sarms)
runtimeResolve sigEnv sc (SEObservedField _ scur _) = runtimeResolve sigEnv sc scur
runtimeResolve _ _ (SEAbsurd _ _) = Just RAbsurd
runtimeResolve _ _ (SELit lit) = Just (RLit lit)

--------------------------------------------------------------------------------
-- Proof 1: resolveEraseAgree (resolveExpr agrees with runtimeResolve . eraseTerm)
--------------------------------------------------------------------------------

lookupVarNamesAcc ::
    foreach (nm :: Name) (idx :: Nat) (sc :: Scope) (j :: Nat) (tr :: TransEntry) ->
    lookupVarAcc nm idx sc :~: Just (MkFoundVar j tr) ->
    lookupNameIdxAcc nm idx (scopeNames sc) :~: Just j
lookupVarNamesAcc _ _ [] _ _ eq = case eq of {}
lookupVarNamesAcc nm idx (MkScopeEntry Nothing _ : rest) j tr eq =
    lookupVarNamesAcc nm (Succ idx) rest j tr eq
lookupVarNamesAcc nm idx (MkScopeEntry (Just x) _ : rest) j tr eq = case sameName nm x of
    True -> case eq of Refl -> Refl
    False -> lookupVarNamesAcc nm (Succ idx) rest j tr eq

eraseWrapCaseAltBody ::
    foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) (r :: Ty) (body :: Expr) ->
    eraseTerm (wrapCaseAltBody q slots env r body) :~: wrapRuntimeAltBody slots (eraseTerm body)
eraseWrapCaseAltBody _ [] _ _ _ = Refl
eraseWrapCaseAltBody q (SEx _ : slots) env r body =
    case eraseWrapCaseAltBody (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) body of
        Refl -> Refl
eraseWrapCaseAltBody q (SEq (MkEqn _ _) : slots) env r body =
    case eraseWrapCaseAltBody (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r) body of
        Refl -> Refl
eraseWrapCaseAltBody q (SEqR (MkEqn _ _) : slots) env r body =
    case eraseWrapCaseAltBody (shiftTy Zero q) slots (shiftArgs Zero env) (shiftTy Zero r) body of
        Refl -> Refl
eraseWrapCaseAltBody q (SSizeOrd _ _ _ _ : slots) env r body =
    case eraseWrapCaseAltBody (shiftTy Zero q) slots (shiftArgs Zero env) (shiftTy Zero r) body of
        Refl -> Refl
eraseWrapCaseAltBody q (SPrimField _ : slots) env r body =
    case eraseWrapCaseAltBody (shiftTy Zero q) slots (shiftArgs Zero env) (shiftTy Zero r) body of
        Refl -> Refl
eraseWrapCaseAltBody q (SField _ _ : slots) env r body =
    case inspect
        (freshFlagTy Zero)
        (galtTy slots (slotFieldPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env)) (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
        Reveal True Refl -> case eraseWrapCaseAltBody (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) body of Refl -> Refl
        Reveal False Refl -> case eraseWrapCaseAltBody (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) body of Refl -> Refl

eraseWrapCaseRAltBody ::
    foreach (q :: Ty) (d :: Nat) (j :: Nat) (fs :: List VanillaField) (env :: List Arg) (idxTy :: Ty) (ts :: List Ty) (acc :: List Ty) (body :: Expr) ->
    eraseTerm (wrapCaseRAltBody q d j fs env idxTy ts acc body) :~: wrapRuntimeAltRBody fs (eraseTerm body)
eraseWrapCaseRAltBody _ _ _ [] _ _ _ _ _ = Refl
eraseWrapCaseRAltBody q d j (MkVanillaField _ _ : fs) env idxTy ts acc body =
    case eraseWrapCaseRAltBody
        (shiftTy Zero q)
        d
        j
        fs
        (ArgTy (TVar Zero) : shiftArgs Zero env)
        (shiftTy Zero idxTy)
        (shiftTys Zero ts)
        (TVar Zero : shiftTys Zero acc)
        body of
        Refl -> Refl

extendAltScopeNames ::
    foreach (cname :: Name) (slots :: List Slot) (sc :: Scope) (bs :: List Name) (sc' :: Scope) ->
    extendAltScope cname slots sc bs :~: ElabOk sc' ->
    extendAltNameScope slots (scopeNames sc) bs :~: Just (scopeNames sc')
extendAltScopeNames _ [] _ [] _ eq = case eq of Refl -> Refl
extendAltScopeNames cname (_ : slots) sc (b : bs) sc' eq =
    extendAltScopeNames cname slots (pushName b sc) bs sc' eq
extendAltScopeNames _ [] _ (_ : _) _ eq = case eq of {}
extendAltScopeNames _ (_ : _) _ [] _ eq = case eq of {}

extendAltRScopeNames ::
    foreach (cname :: Name) (fs :: List VanillaField) (sc :: Scope) (bs :: List Name) (eqNm :: Name) (sc' :: Scope) ->
    extendAltRScope cname fs sc bs eqNm :~: ElabOk sc' ->
    extendAltRNameScope fs (scopeNames sc) bs eqNm :~: Just (scopeNames sc')
extendAltRScopeNames _ [] _ [] _ _ eq = case eq of Refl -> Refl
extendAltRScopeNames cname (_ : fs) sc (b : bs) eqNm sc' eq =
    extendAltRScopeNames cname fs (pushName b sc) bs eqNm sc' eq
extendAltRScopeNames _ [] _ (_ : _) _ _ eq = case eq of {}
extendAltRScopeNames _ (_ : _) _ [] _ _ eq = case eq of {}

eraseResolvedAlts :: List ResolvedAlt -> List RuntimeAlt
eraseResolvedAlts [] = []
eraseResolvedAlts (MkResolvedAlt nm e : rest) = MkRuntimeAlt nm (eraseTerm e) : eraseResolvedAlts rest

checkUniqueEraseAgree ::
    foreach (seen :: List Name) (xs :: List ResolvedAlt) ->
    checkUniqueResolved seen xs :~: ElabOk 'CheckOk ->
    checkUniqueRuntime seen (eraseResolvedAlts xs) :~: Just 'CheckOk
checkUniqueEraseAgree _ [] Refl = Refl
checkUniqueEraseAgree seen (MkResolvedAlt nm _ : rest) eq = case memName nm seen of
    True -> case eq of {}
    False -> checkUniqueEraseAgree (nm : seen) rest eq

findAltEraseAgree ::
    foreach (nm :: Name) (xs :: List ResolvedAlt) (e :: Expr) ->
    findResolvedAlt nm xs :~: Just e ->
    findRuntimeAlt nm (eraseResolvedAlts xs) :~: Just (eraseTerm e)
findAltEraseAgree _ [] _ eq = case eq of {}
findAltEraseAgree nm (MkResolvedAlt cname _ : rest) e eq = case sameName nm cname of
    True -> case eq of Refl -> Refl
    False -> findAltEraseAgree nm rest e eq

-- | Proof-carrying result of resolving a surface expression alongside its runtime erasure agreement.
type ResolvedExprWithRuntime :: SigEnv -> Scope -> SExpr -> Type
data ResolvedExprWithRuntime sigEnv sc se where
    MkResolvedExprWithRuntime ::
        foreach (e :: Expr) ->
        runtimeResolve sigEnv (scopeNames sc) se :~: Just (eraseTerm e) ->
        ResolvedExprWithRuntime sigEnv sc se

type ConArgsWithRuntime :: SigEnv -> Scope -> List SlotTag -> List SConArg -> Type
data ConArgsWithRuntime sigEnv sc tags sargs where
    MkConArgsWithRuntime ::
        List Ty ->
        List RArg ->
        foreach (es :: List Expr) ->
        runtimeConArgs sigEnv (scopeNames sc) tags sargs :~: Just (eraseTerms es) ->
        ConArgsWithRuntime sigEnv sc tags sargs

type AltsWithRuntime :: SigEnv -> Scope -> List Name -> List Con -> List SAlt -> Type
data AltsWithRuntime sigEnv sc cnames cs salts where
    MkAltsWithRuntime ::
        foreach (resolved :: List ResolvedAlt) ->
        runtimeAlts sigEnv (scopeNames sc) cnames cs salts :~: Just (eraseResolvedAlts resolved) ->
        AltsWithRuntime sigEnv sc cnames cs salts

type AltRsWithRuntime :: SigEnv -> Scope -> List Name -> List Con -> List SAltR -> Type
data AltRsWithRuntime sigEnv sc cnames cs salts where
    MkAltRsWithRuntime ::
        foreach (resolved :: List ResolvedAlt) ->
        runtimeAltRs sigEnv (scopeNames sc) cnames cs salts :~: Just (eraseResolvedAlts resolved) ->
        AltRsWithRuntime sigEnv sc cnames cs salts

type OrderedAltsAccWithRuntime :: List Name -> List ResolvedAlt -> Type
data OrderedAltsAccWithRuntime cnames resolved where
    MkOrderedAltsAccWithRuntime ::
        foreach (alts :: List Expr) ->
        orderRuntimeAltsAcc cnames (eraseResolvedAlts resolved) :~: Just (eraseTerms alts) ->
        OrderedAltsAccWithRuntime cnames resolved

type OrderedAltsWithRuntime :: List Name -> List ResolvedAlt -> Type
data OrderedAltsWithRuntime cnames resolved where
    MkOrderedAltsWithRuntime ::
        foreach (alts :: List Expr) ->
        orderRuntimeAlts cnames (eraseResolvedAlts resolved) :~: Just (eraseTerms alts) ->
        OrderedAltsWithRuntime cnames resolved

orderResolvedAltsAccWithRuntime ::
    foreach (cnames :: List Name) (resolved :: List ResolvedAlt) ->
    ElabResult (OrderedAltsAccWithRuntime cnames resolved)
orderResolvedAltsAccWithRuntime [] _ = ElabOk (MkOrderedAltsAccWithRuntime [] Refl)
orderResolvedAltsAccWithRuntime (cname : cnames) resolved =
    case inspect (findResolvedAlt cname) resolved of
        Reveal Nothing _ -> ElabErr (ErrMissingAlt cname)
        Reveal (Just e) eqFind -> case orderResolvedAltsAccWithRuntime cnames resolved of
            ElabErr err -> ElabErr err
            ElabOk (MkOrderedAltsAccWithRuntime rest eqRest) ->
                case findAltEraseAgree cname resolved e eqFind of
                    Refl -> case eqRest of
                        Refl -> ElabOk (MkOrderedAltsAccWithRuntime (e : rest) Refl)

orderResolvedAltsWithRuntime ::
    foreach (cnames :: List Name) (resolved :: List ResolvedAlt) ->
    ElabResult (OrderedAltsWithRuntime cnames resolved)
orderResolvedAltsWithRuntime cnames resolved =
    case inspect (checkUniqueResolved []) resolved of
        Reveal (ElabErr err) _ -> ElabErr err
        Reveal (ElabOk CheckOk) eqUniq ->
            case checkUniqueEraseAgree [] resolved eqUniq of
                Refl -> case orderResolvedAltsAccWithRuntime cnames resolved of
                    ElabErr err -> ElabErr err
                    ElabOk (MkOrderedAltsAccWithRuntime alts eqAcc) ->
                        ElabOk (MkOrderedAltsWithRuntime alts eqAcc)

resConArgsWithRuntime ::
    foreach (sigEnv :: SigEnv) (sc :: Scope) ->
    Name ->
    foreach (tags :: List SlotTag) (sargs :: List SConArg) ->
    ElabResult (ConArgsWithRuntime sigEnv sc tags sargs)
resConArgsWithRuntime _ _ _ [] [] = ElabOk (MkConArgsWithRuntime [] [] [] Refl)
resConArgsWithRuntime sigEnv sc cname (TagTy : tags) (SArgTy st : args) =
    case resolveTy sigEnv sc st of
        ElabErr err -> ElabErr err
        ElabOk t -> case resConArgsWithRuntime sigEnv sc cname tags args of
            ElabErr err -> ElabErr err
            ElabOk (MkConArgsWithRuntime xs kos es eqRest) ->
                ElabOk (MkConArgsWithRuntime (t : xs) kos es eqRest)
resConArgsWithRuntime sigEnv sc cname (TagTyK : tags) (SArgTy st : args) =
    case resolveTy sigEnv sc st of
        ElabErr err -> ElabErr err
        ElabOk t -> case resConArgsWithRuntime sigEnv sc cname tags args of
            ElabErr err -> ElabErr err
            ElabOk (MkConArgsWithRuntime xs kos es eqRest) ->
                ElabOk (MkConArgsWithRuntime (t : xs) kos es eqRest)
resConArgsWithRuntime sigEnv sc cname (TagTyArr : tags) (SArgTy st : args) =
    case resolveTy sigEnv sc st of
        ElabErr err -> ElabErr err
        ElabOk t -> case resConArgsWithRuntime sigEnv sc cname tags args of
            ElabErr err -> ElabErr err
            ElabOk (MkConArgsWithRuntime xs kos es eqRest) ->
                ElabOk (MkConArgsWithRuntime (t : xs) kos es eqRest)
resConArgsWithRuntime sigEnv sc cname (TagCo : tags) (SArgCo sco : args) =
    case resolveCo sigEnv sc sco of
        ElabErr err -> ElabErr err
        ElabOk c -> case resConArgsWithRuntime sigEnv sc cname tags args of
            ElabErr err -> ElabErr err
            ElabOk (MkConArgsWithRuntime xs kos es eqRest) ->
                ElabOk (MkConArgsWithRuntime xs (RANom c : kos) es eqRest)
resConArgsWithRuntime sigEnv sc cname (TagCo : tags) (SArgRCo sr : args) =
    case resolveRCo sigEnv sc sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resConArgsWithRuntime sigEnv sc cname tags args of
            ElabErr err -> ElabErr err
            ElabOk (MkConArgsWithRuntime xs kos es eqRest) ->
                ElabOk (MkConArgsWithRuntime xs (RARep r : kos) es eqRest)
resConArgsWithRuntime sigEnv sc cname (TagTm : tags) (SArgTm se : args) =
    case resolveExprWithRuntime sigEnv sc se of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime e eqE) ->
            case resConArgsWithRuntime sigEnv sc cname tags args of
                ElabErr err -> ElabErr err
                ElabOk (MkConArgsWithRuntime xs kos es eqRest) ->
                    case eqE of
                        Refl -> case eqRest of
                            Refl -> ElabOk (MkConArgsWithRuntime xs kos (e : es) Refl)
resConArgsWithRuntime sigEnv sc cname (TagPrim : tags) (SArgTm se : args) =
    case resolveExprWithRuntime sigEnv sc se of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime e eqE) ->
            case resConArgsWithRuntime sigEnv sc cname tags args of
                ElabErr err -> ElabErr err
                ElabOk (MkConArgsWithRuntime xs kos es eqRest) ->
                    case eqE of
                        Refl -> case eqRest of
                            Refl -> ElabOk (MkConArgsWithRuntime xs kos (e : es) Refl)
resConArgsWithRuntime _ _ cname _ _ = ElabErr (ErrConArgMismatch cname)

resAltsWithRuntime ::
    foreach (sigEnv :: SigEnv) (sc :: Scope) (q :: Ty) (cnames :: List Name) (cs :: List Con) (tyEnv :: List Arg) (resTy' :: Ty) (salts :: List SAlt) ->
    ElabResult (AltsWithRuntime sigEnv sc cnames cs salts)
resAltsWithRuntime _ _ _ _ _ _ _ [] = ElabOk (MkAltsWithRuntime [] Refl)
resAltsWithRuntime sigEnv sc q cnames cs tyEnv resTy' (SAlt cname binders body : rest) =
    case inspect (findConSpec cname Zero cnames) cs of
        Reveal Nothing _ -> ElabErr (ErrUnknownCon cname)
        Reveal (Just (MkConSpec _ slots)) eqSpec ->
            case inspect (extendAltScope cname slots sc) binders of
                Reveal (ElabErr err) _ -> ElabErr err
                Reveal (ElabOk bodySc) eqExt ->
                    case resolveExprWithRuntime sigEnv bodySc body of
                        ElabErr err -> ElabErr err
                        ElabOk (MkResolvedExprWithRuntime body' eqBody) ->
                            case resAltsWithRuntime sigEnv sc q cnames cs tyEnv resTy' rest of
                                ElabErr err -> ElabErr err
                                ElabOk (MkAltsWithRuntime more eqMore) ->
                                    case eqSpec of
                                        Refl -> case extendAltScopeNames cname slots sc binders bodySc eqExt of
                                            Refl -> case eqBody of
                                                Refl -> case eraseWrapCaseAltBody q slots tyEnv resTy' body' of
                                                    Refl -> case eqMore of
                                                        Refl ->
                                                            ElabOk
                                                                ( MkAltsWithRuntime
                                                                    (MkResolvedAlt cname (wrapCaseAltBody q slots tyEnv resTy' body') : more)
                                                                    Refl
                                                                )

resAltRsWithRuntime ::
    foreach (sigEnv :: SigEnv) (sc :: Scope) (q :: Ty) (d :: Nat) (idxTy :: Ty) (ts :: List Ty) (cnames :: List Name) (cs :: List Con) (salts :: List SAltR) ->
    ElabResult (AltRsWithRuntime sigEnv sc cnames cs salts)
resAltRsWithRuntime _ _ _ _ _ _ _ _ [] = ElabOk (MkAltRsWithRuntime [] Refl)
resAltRsWithRuntime sigEnv sc q d idxTy ts cnames cs (SAltR cname binders eqNm body : rest) =
    case inspect (findConSpec cname Zero cnames) cs of
        Reveal Nothing _ -> ElabErr (ErrUnknownCon cname)
        Reveal (Just (MkConSpec j slots)) eqSpec ->
            case inspect extractVanillaFields slots of
                Reveal Nothing _ -> ElabErr (ErrNotVanillaCon cname)
                Reveal (Just fts) eqFts ->
                    case inspect (extendAltRScope cname fts sc binders) eqNm of
                        Reveal (ElabErr err) _ -> ElabErr err
                        Reveal (ElabOk bodySc) eqExt ->
                            case resolveExprWithRuntime sigEnv bodySc body of
                                ElabErr err -> ElabErr err
                                ElabOk (MkResolvedExprWithRuntime body' eqBody) ->
                                    case resAltRsWithRuntime sigEnv sc q d idxTy ts cnames cs rest of
                                        ElabErr err -> ElabErr err
                                        ElabOk (MkAltRsWithRuntime more eqMore) ->
                                            case eqSpec of
                                                Refl -> case eqFts of
                                                    Refl -> case extendAltRScopeNames cname fts sc binders eqNm bodySc eqExt of
                                                        Refl -> case eqBody of
                                                            Refl -> case eraseWrapCaseRAltBody q d j fts (tyArgs (revTys ts)) idxTy ts [] body' of
                                                                Refl -> case eqMore of
                                                                    Refl ->
                                                                        ElabOk
                                                                            ( MkAltRsWithRuntime
                                                                                (MkResolvedAlt cname (wrapCaseRAltBody q d j fts (tyArgs (revTys ts)) idxTy ts [] body') : more)
                                                                                Refl
                                                                            )

type ExprsWithRuntime :: SigEnv -> Scope -> List SExpr -> Type
data ExprsWithRuntime sigEnv sc ses where
    MkExprsWithRuntime ::
        foreach (es :: List Expr) ->
        runtimeExprs sigEnv (scopeNames sc) ses :~: Just (eraseTerms es) ->
        ExprsWithRuntime sigEnv sc ses

type LitAltsWithRuntime :: SigEnv -> Scope -> List SLitAlt -> Type
data LitAltsWithRuntime sigEnv sc slalts where
    MkLitAltsWithRuntime ::
        foreach (es :: List Expr) ->
        runtimeLitAlts sigEnv (scopeNames sc) slalts :~: Just (eraseTerms es) ->
        LitAltsWithRuntime sigEnv sc slalts

resExprsWithRuntime ::
    foreach (sigEnv :: SigEnv) (sc :: Scope) (ses :: List SExpr) ->
    ElabResult (ExprsWithRuntime sigEnv sc ses)
resExprsWithRuntime _ _ [] = ElabOk (MkExprsWithRuntime [] Refl)
resExprsWithRuntime sigEnv sc (se : rest) = case resolveExprWithRuntime sigEnv sc se of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime e eqE) -> case resExprsWithRuntime sigEnv sc rest of
        ElabErr err -> ElabErr err
        ElabOk (MkExprsWithRuntime es eqEs) -> case eqE of
            Refl -> case eqEs of
                Refl -> ElabOk (MkExprsWithRuntime (e : es) Refl)

resLitAltsWithRuntime ::
    foreach (sigEnv :: SigEnv) (sc :: Scope) (slalts :: List SLitAlt) ->
    ElabResult (LitAltsWithRuntime sigEnv sc slalts)
resLitAltsWithRuntime _ _ [] = ElabOk (MkLitAltsWithRuntime [] Refl)
resLitAltsWithRuntime sigEnv sc (SLitAlt _ nm sbody : rest) =
    case resolveExprWithRuntime sigEnv (pushName nm sc) sbody of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime body eqBody) -> case resLitAltsWithRuntime sigEnv sc rest of
            ElabErr err -> ElabErr err
            ElabOk (MkLitAltsWithRuntime more eqMore) -> case eqBody of
                Refl -> case eqMore of
                    Refl -> ElabOk (MkLitAltsWithRuntime (body : more) Refl)

{- | Resolve a surface expression to a kernel 'Expr' and simultaneously prove
that 'runtimeResolve' agrees with 'eraseTerm' on the result.
-}
resolveExprWithRuntime ::
    foreach (sigEnv :: SigEnv) (sc :: Scope) (se :: SExpr) ->
    ElabResult (ResolvedExprWithRuntime sigEnv sc se)
resolveExprWithRuntime _ sc (SEVar nm) = case inspect (lookupVar nm) sc of
    Reveal Nothing _ -> ElabErr (ErrUnknownVar nm)
    Reveal (Just (MkFoundVar idx tr)) eqFound ->
        case lookupVarNamesAcc nm Zero sc idx tr eqFound of
            Refl -> ElabOk (MkResolvedExprWithRuntime (EVar idx) Refl)
resolveExprWithRuntime _ _ (SEMatch mf) = ElabOk (MkResolvedExprWithRuntime (EMatch mf) Refl)
resolveExprWithRuntime _ _ SEMultOne = ElabOk (MkResolvedExprWithRuntime EMultOne Refl)
resolveExprWithRuntime _ _ SEMultMany = ElabOk (MkResolvedExprWithRuntime EMultMany Refl)
resolveExprWithRuntime sigEnv sc (SEMultMul se1 se2) = case resolveExprWithRuntime sigEnv sc se1 of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime e1 eq1) -> case resolveExprWithRuntime sigEnv sc se2 of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime e2 eq2) -> case eq1 of
            Refl -> case eq2 of
                Refl -> ElabOk (MkResolvedExprWithRuntime (EMultMul e1 e2) Refl)
resolveExprWithRuntime sigEnv sc (SELam smp nm sa sb) = case resolveTy sigEnv sc smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resolveTy sigEnv sc sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resolveExprWithRuntime sigEnv (pushName nm sc) sb of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime b eqB) -> case eqB of
                Refl -> ElabOk (MkResolvedExprWithRuntime (ELam ModeP mp a b) Refl)
resolveExprWithRuntime sigEnv sc (SELamR vis smp nm sa sb) = case resolveTy sigEnv sc smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resolveTy sigEnv sc sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resolveExprWithRuntime sigEnv (pushName nm sc) sb of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime b eqB) -> case eqB of
                Refl -> ElabOk (MkResolvedExprWithRuntime (ELamR ModeP vis mp a b) Refl)
resolveExprWithRuntime sigEnv sc (SEIntAdd width sf sa) = case resolveExprWithRuntime sigEnv sc sf of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime f eqF) -> case resolveExprWithRuntime sigEnv sc sa of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime a eqA) -> case eqF of
            Refl -> case eqA of
                Refl -> ElabOk (MkResolvedExprWithRuntime (EIntAdd width f a) Refl)
resolveExprWithRuntime sigEnv sc (SESolo sf) = case resolveExprWithRuntime sigEnv sc sf of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime field eqField) -> case eqField of
        Refl -> ElabOk (MkResolvedExprWithRuntime (ESolo field) Refl)
resolveExprWithRuntime sigEnv sc (SECaseSolo sf sa) = case resolveExprWithRuntime sigEnv sc sf of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime f eqF) -> case resolveExprWithRuntime sigEnv sc sa of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime a eqA) -> case eqF of
            Refl -> case eqA of
                Refl -> ElabOk (MkResolvedExprWithRuntime (ECaseSolo f a) Refl)
resolveExprWithRuntime sigEnv sc (SEApp sf sa) = case resolveExprWithRuntime sigEnv sc sf of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime f eqF) -> case resolveExprWithRuntime sigEnv sc sa of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime a eqA) -> case eqF of
            Refl -> case eqA of
                Refl -> ElabOk (MkResolvedExprWithRuntime (EApp f a) Refl)
resolveExprWithRuntime sigEnv sc (SETLam nm sk sb) = case resolveKind sigEnv sc sk of
    ElabErr err -> ElabErr err
    ElabOk k -> case resolveExprWithRuntime sigEnv (pushName nm sc) sb of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime b eqB) -> case eqB of
            Refl -> ElabOk (MkResolvedExprWithRuntime (ETLam ModeP k b) Refl)
resolveExprWithRuntime sigEnv sc (SETApp se st) = case resolveExprWithRuntime sigEnv sc se of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime e eqE) -> case resolveTy sigEnv sc st of
        ElabErr err -> ElabErr err
        ElabOk t -> case eqE of
            Refl -> ElabOk (MkResolvedExprWithRuntime (ETApp e t) Refl)
resolveExprWithRuntime sigEnv sc (SECoLam mnm sl sr sb) = case resolveTy sigEnv sc sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resolveTy sigEnv sc sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resolveExprWithRuntime sigEnv (pushMaybeName mnm sc) sb of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime b eqB) -> case eqB of
                Refl -> ElabOk (MkResolvedExprWithRuntime (ECoLam l r b) Refl)
resolveExprWithRuntime sigEnv sc (SECoLamR mnm sl sr sb) = case resolveTy sigEnv sc sl of
    ElabErr err -> ElabErr err
    ElabOk l -> case resolveTy sigEnv sc sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case resolveExprWithRuntime sigEnv (pushMaybeName mnm sc) sb of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime b eqB) -> case eqB of
                Refl -> ElabOk (MkResolvedExprWithRuntime (ECoLamR l r b) Refl)
resolveExprWithRuntime sigEnv sc (SECoApp se sco) = case resolveExprWithRuntime sigEnv sc se of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime e eqE) -> case resolveCo sigEnv sc sco of
        ElabErr err -> ElabErr err
        ElabOk c -> case eqE of
            Refl -> ElabOk (MkResolvedExprWithRuntime (ECoApp e c) Refl)
resolveExprWithRuntime sigEnv sc (SECoAppR se sr) = case resolveExprWithRuntime sigEnv sc se of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime e eqE) -> case resolveRCo sigEnv sc sr of
        ElabErr err -> ElabErr err
        ElabOk r -> case eqE of
            Refl -> ElabOk (MkResolvedExprWithRuntime (ECoAppR e r) Refl)
resolveExprWithRuntime sigEnv sc (SECast se sco) = case resolveExprWithRuntime sigEnv sc se of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime e eqE) -> case resolveCo sigEnv sc sco of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (MkResolvedExprWithRuntime (ECast e c) eqE)
resolveExprWithRuntime sigEnv sc (SECastR se sr) = case resolveExprWithRuntime sigEnv sc se of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime e eqE) -> case resolveRCo sigEnv sc sr of
        ElabErr err -> ElabErr err
        ElabOk r -> ElabOk (MkResolvedExprWithRuntime (ECastR e r) eqE)
resolveExprWithRuntime sigEnv sc (SESubMult se ssc) = case resolveExprWithRuntime sigEnv sc se of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime e eqE) -> case resolveSubMultCo sigEnv sc ssc of
        ElabErr err -> ElabErr err
        ElabOk sc' -> ElabOk (MkResolvedExprWithRuntime (ESubMult e sc') eqE)
resolveExprWithRuntime sigEnv sc (SECon cname sts sargs) =
    case inspect (lookupConMeta cname) (rawCons (sigEnvRaw sigEnv)) of
        Reveal Nothing _ -> ElabErr (ErrUnknownCon cname)
        Reveal (Just (MkConMeta _ d j isNew tags)) eqCon -> case isNew of
            True -> ElabErr (ErrNotDatatype cname)
            False -> case resTys (MkResEnv sigEnv sc) sts of
                ElabErr err -> ElabErr err
                ElabOk ts -> case resConArgsWithRuntime sigEnv sc cname tags sargs of
                    ElabErr err -> ElabErr err
                    ElabOk (MkConArgsWithRuntime xs kos es eqArgs) ->
                        case eqCon of
                            Refl -> case eqArgs of
                                Refl -> ElabOk (MkResolvedExprWithRuntime (ECon d j ts tags xs kos es) Refl)
resolveExprWithRuntime sigEnv sc (SENewWrap nm sts se) =
    case lookupNewtypeDecl nm (sigEnvRaw sigEnv) of
        Nothing -> ElabErr (ErrNotNewtype nm)
        Just d -> case resTys (MkResEnv sigEnv sc) sts of
            ElabErr err -> ElabErr err
            ElabOk ts -> case resolveExprWithRuntime sigEnv sc se of
                ElabErr err -> ElabErr err
                ElabOk (MkResolvedExprWithRuntime e eqE) ->
                    ElabOk (MkResolvedExprWithRuntime (ECastR e (RCoSym (RCoNew d ts))) eqE)
resolveExprWithRuntime sigEnv sc (SENewUnwrap nm sts se) =
    case lookupNewtypeDecl nm (sigEnvRaw sigEnv) of
        Nothing -> ElabErr (ErrNotNewtype nm)
        Just d -> case resTys (MkResEnv sigEnv sc) sts of
            ElabErr err -> ElabErr err
            ElabOk ts -> case resolveExprWithRuntime sigEnv sc se of
                ElabErr err -> ElabErr err
                ElabOk (MkResolvedExprWithRuntime e eqE) ->
                    ElabOk (MkResolvedExprWithRuntime (ECastR e (RCoNew d ts)) eqE)
resolveExprWithRuntime sigEnv sc (SECase sq sscrut sscrutTy sresTy salts) =
    case resolveTy sigEnv sc sq of
        ElabErr err -> ElabErr err
        ElabOk q -> case resolveExprWithRuntime sigEnv sc sscrut of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime scrut eqScrut) -> case resolveTy sigEnv sc sscrutTy of
                ElabErr err -> ElabErr err
                ElabOk scrutTy -> case resolveTy sigEnv sc sresTy of
                    ElabErr err -> ElabErr err
                    ElabOk resTy' -> case tConSpine scrutTy of
                        NoConSpine -> ElabErr ErrBadCaseScrutTy
                        IsCastSpine -> ElabErr ErrBadCaseScrutTy
                        IsConSpine d ts -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
                            Reveal Nothing _ -> ElabErr ErrBadCaseScrutTy
                            Reveal (Just d') eqHead -> case sameNat d d' of
                                False -> ElabErr ErrBadCaseScrutTy
                                True -> case sameNatTrue d d' Refl of
                                    Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                                        Reveal (Just (MkDecl _ cs)) eqDecl ->
                                            case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                                                Reveal (Just (MkTypeMeta _ _ DeclData cnames)) eqMeta ->
                                                    case resAltsWithRuntime sigEnv sc q cnames cs (tyArgs (revTys ts)) resTy' salts of
                                                        ElabErr err -> ElabErr err
                                                        ElabOk (MkAltsWithRuntime resolved eqAlts) ->
                                                            case orderResolvedAltsWithRuntime cnames resolved of
                                                                ElabErr err -> ElabErr err
                                                                ElabOk (MkOrderedAltsWithRuntime alts eqOrd) ->
                                                                    case eqScrut of
                                                                        Refl -> case eqHead of
                                                                            Refl -> case eqDecl of
                                                                                Refl -> case eqMeta of
                                                                                    Refl -> case eqAlts of
                                                                                        Refl -> case eqOrd of
                                                                                            Refl -> ElabOk (MkResolvedExprWithRuntime (ECase q scrut resTy' alts) Refl)
                                                _ -> ElabErr ErrBadCaseScrutTy
                                        _ -> ElabErr ErrBadCaseScrutTy
resolveExprWithRuntime sigEnv sc (SECaseR sq sscrut sscrutTy sresTy salts) =
    case resolveTy sigEnv sc sq of
        ElabErr err -> ElabErr err
        ElabOk q -> case resolveExprWithRuntime sigEnv sc sscrut of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime scrut eqScrut) -> case resolveTy sigEnv sc sscrutTy of
                ElabErr err -> ElabErr err
                ElabOk scrutTy -> case resolveTy sigEnv sc sresTy of
                    ElabErr err -> ElabErr err
                    ElabOk resTy' -> case tConSpine scrutTy of
                        NoConSpine -> ElabErr ErrBadCaseScrutTy
                        IsCastSpine -> ElabErr ErrBadCaseScrutTy
                        IsConSpine d ts -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
                            Reveal Nothing _ -> ElabErr ErrBadCaseScrutTy
                            Reveal (Just d') eqHead -> case sameNat d d' of
                                False -> ElabErr ErrBadCaseScrutTy
                                True -> case sameNatTrue d d' Refl of
                                    Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                                        Reveal (Just (MkDecl _ cs)) eqDecl ->
                                            case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                                                Reveal (Just (MkTypeMeta _ _ DeclData cnames)) eqMeta ->
                                                    case resAltRsWithRuntime sigEnv sc q d (reflect scrut) ts cnames cs salts of
                                                        ElabErr err -> ElabErr err
                                                        ElabOk (MkAltRsWithRuntime resolved eqAlts) ->
                                                            case orderResolvedAltsWithRuntime cnames resolved of
                                                                ElabErr err -> ElabErr err
                                                                ElabOk (MkOrderedAltsWithRuntime alts eqOrd) ->
                                                                    case eqScrut of
                                                                        Refl -> case eqHead of
                                                                            Refl -> case eqDecl of
                                                                                Refl -> case eqMeta of
                                                                                    Refl -> case eqAlts of
                                                                                        Refl -> case eqOrd of
                                                                                            Refl ->
                                                                                                ElabOk
                                                                                                    ( MkResolvedExprWithRuntime
                                                                                                        (ECaseR q (reflect scrut) scrut (CoRefl (reflect scrut)) resTy' alts)
                                                                                                        Refl
                                                                                                    )
                                                _ -> ElabErr ErrBadCaseScrutTy
                                        _ -> ElabErr ErrBadCaseScrutTy
resolveExprWithRuntime sigEnv sc (SECaseRaw _ sq sscrut sresTy salts) = case resolveTy sigEnv sc sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resolveExprWithRuntime sigEnv sc sscrut of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime scrut eqScrut) -> case resolveTy sigEnv sc sresTy of
            ElabErr err -> ElabErr err
            ElabOk resTy' -> case resExprsWithRuntime sigEnv sc salts of
                ElabErr err -> ElabErr err
                ElabOk (MkExprsWithRuntime alts eqAlts) -> case eqScrut of
                    Refl -> case eqAlts of
                        Refl -> ElabOk (MkResolvedExprWithRuntime (ECase q scrut resTy' alts) Refl)
resolveExprWithRuntime sigEnv sc (SECaseRRaw _ sq sidx sscrut sco sresTy salts) = case resolveTy sigEnv sc sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resolveTy sigEnv sc sidx of
        ElabErr err -> ElabErr err
        ElabOk idx -> case resolveExprWithRuntime sigEnv sc sscrut of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime scrut eqScrut) -> case resolveCo sigEnv sc sco of
                ElabErr err -> ElabErr err
                ElabOk co -> case resolveTy sigEnv sc sresTy of
                    ElabErr err -> ElabErr err
                    ElabOk resTy' -> case resExprsWithRuntime sigEnv sc salts of
                        ElabErr err -> ElabErr err
                        ElabOk (MkExprsWithRuntime alts eqAlts) -> case eqScrut of
                            Refl -> case eqAlts of
                                Refl -> ElabOk (MkResolvedExprWithRuntime (ECaseR q idx scrut co resTy' alts) Refl)
resolveExprWithRuntime sigEnv sc (SECaseMatch sscrut sresTy sm su) = case resolveExprWithRuntime sigEnv sc sscrut of
    ElabErr err -> ElabErr err
    ElabOk (MkResolvedExprWithRuntime scrut eqScrut) -> case resolveTy sigEnv sc sresTy of
        ElabErr err -> ElabErr err
        ElabOk resTy' -> case resolveExprWithRuntime sigEnv sc sm of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime m eqM) -> case resolveExprWithRuntime sigEnv sc su of
                ElabErr err -> ElabErr err
                ElabOk (MkResolvedExprWithRuntime u eqU) -> case eqScrut of
                    Refl -> case eqM of
                        Refl -> case eqU of
                            Refl -> ElabOk (MkResolvedExprWithRuntime (ECaseMatch scrut resTy' m u) Refl)
resolveExprWithRuntime sigEnv sc (SECaseLit sscrut sresTy slalts defNm sdef) =
    case resolveExprWithRuntime sigEnv sc sscrut of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime scrut eqScrut) -> case resolveTy sigEnv sc sresTy of
            ElabErr err -> ElabErr err
            ElabOk resTy' -> case resLitAltsWithRuntime sigEnv sc slalts of
                ElabErr err -> ElabErr err
                ElabOk (MkLitAltsWithRuntime arms eqArms) ->
                    case resolveExprWithRuntime sigEnv (pushName defNm sc) sdef of
                        ElabErr err -> ElabErr err
                        ElabOk (MkResolvedExprWithRuntime def eqDef) -> case eqScrut of
                            Refl -> case eqArms of
                                Refl -> case eqDef of
                                    Refl -> ElabOk (MkResolvedExprWithRuntime (ECaseLit scrut resTy' (litAltKeys slalts) arms def) Refl)
resolveExprWithRuntime sigEnv sc (SELet smp nm sa se1 se2) = case resolveTy sigEnv sc smp of
    ElabErr err -> ElabErr err
    ElabOk mp -> case resolveTy sigEnv sc sa of
        ElabErr err -> ElabErr err
        ElabOk a -> case resolveExprWithRuntime sigEnv sc se1 of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime e1 eqE1) -> case resolveExprWithRuntime sigEnv (pushName nm sc) se2 of
                ElabErr err -> ElabErr err
                ElabOk (MkResolvedExprWithRuntime e2 eqE2) -> case eqE1 of
                    Refl -> case eqE2 of
                        Refl -> ElabOk (MkResolvedExprWithRuntime (ELet mp a e1 e2) Refl)
resolveExprWithRuntime sigEnv sc (SEFix nm sa sb) = case resolveTy sigEnv sc sa of
    ElabErr err -> ElabErr err
    ElabOk a -> case resolveExprWithRuntime sigEnv (pushName nm sc) sb of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime b eqB) -> case eqB of
            Refl -> ElabOk (MkResolvedExprWithRuntime (EFix a b) Refl)
resolveExprWithRuntime sigEnv sc (SEPack sschema sw se) = case resolveTy sigEnv sc sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resolveTy sigEnv sc sw of
        ElabErr err -> ElabErr err
        ElabOk w -> case resolveExprWithRuntime sigEnv sc se of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime e eqE) ->
                ElabOk (MkResolvedExprWithRuntime (EPack schema w e) eqE)
resolveExprWithRuntime sigEnv sc (SEUnpack sq wnm xnm sschema sp sr sbody) = case resolveTy sigEnv sc sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resolveTy sigEnv sc sschema of
        ElabErr err -> ElabErr err
        ElabOk schema -> case resolveExprWithRuntime sigEnv sc sp of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime p eqP) -> case resolveTy sigEnv sc sr of
                ElabErr err -> ElabErr err
                ElabOk r -> case resolveExprWithRuntime sigEnv (pushName xnm (pushName wnm sc)) sbody of
                    ElabErr err -> ElabErr err
                    ElabOk (MkResolvedExprWithRuntime body eqBody) -> case eqP of
                        Refl -> case eqBody of
                            Refl -> ElabOk (MkResolvedExprWithRuntime (EUnpack q schema p r body) Refl)
resolveExprWithRuntime sigEnv sc (SEUnpackPack sq wnm xnm sschema sw spayload sbody) = case resolveTy sigEnv sc sq of
    ElabErr err -> ElabErr err
    ElabOk q -> case resolveTy sigEnv sc sschema of
        ElabErr err -> ElabErr err
        ElabOk schema -> case resolveTy sigEnv sc sw of
            ElabErr err -> ElabErr err
            ElabOk w -> case resolveExprWithRuntime sigEnv sc spayload of
                ElabErr err -> ElabErr err
                ElabOk (MkResolvedExprWithRuntime payload eqP) ->
                    case resolveExprWithRuntime sigEnv (pushName xnm (pushName wnm sc)) sbody of
                        ElabErr err -> ElabErr err
                        ElabOk (MkResolvedExprWithRuntime body eqBody) -> case eqP of
                            Refl -> case eqBody of
                                Refl -> ElabOk (MkResolvedExprWithRuntime (EUnpackPack q schema w payload body) Refl)
resolveExprWithRuntime sigEnv sc (SEUnpackCase wnm sschema spkg sr sarms) = case resolveTy sigEnv sc sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resolveExprWithRuntime sigEnv sc spkg of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime pkg eqP) -> case resolveTy sigEnv sc sr of
            ElabErr err -> ElabErr err
            ElabOk r -> case resExprsWithRuntime sigEnv (pushName wnm sc) sarms of
                ElabErr err -> ElabErr err
                ElabOk (MkExprsWithRuntime arms eqArms) -> case eqP of
                    Refl -> case eqArms of
                        Refl -> ElabOk (MkResolvedExprWithRuntime (EUnpackCase schema pkg r arms) Refl)
resolveExprWithRuntime sigEnv sc (SEUnpackNested w1 w2 sschema spkg sr sarms) = case resolveTy sigEnv sc sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resolveExprWithRuntime sigEnv sc spkg of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime pkg eqP) -> case resolveTy sigEnv sc sr of
            ElabErr err -> ElabErr err
            ElabOk r -> case resExprsWithRuntime sigEnv (pushName w2 (pushName w1 sc)) sarms of
                ElabErr err -> ElabErr err
                ElabOk (MkExprsWithRuntime arms eqArms) -> case eqP of
                    Refl -> case eqArms of
                        Refl -> ElabOk (MkResolvedExprWithRuntime (EUnpackNested schema pkg r arms) Refl)
resolveExprWithRuntime sigEnv sc (SEPrivateField sschema sorig scur) = case resolveTy sigEnv sc sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resolveExpr sigEnv sc sorig of
        ElabErr err -> ElabErr err
        ElabOk orig -> case resolveExprWithRuntime sigEnv sc scur of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime cur eqCur) ->
                ElabOk (MkResolvedExprWithRuntime (EPrivateField schema orig cur) eqCur)
resolveExprWithRuntime sigEnv sc (SEObservedCase wnm onm sschema sorig scur sr sarms) = case resolveTy sigEnv sc sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resolveExprWithRuntime sigEnv sc sorig of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime orig eqOrig) -> case resolveExprWithRuntime sigEnv sc scur of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime cur eqCur) -> case resolveTy sigEnv sc sr of
                ElabErr err -> ElabErr err
                ElabOk r -> case resExprsWithRuntime sigEnv (pushName onm (pushName wnm sc)) sarms of
                    ElabErr err -> ElabErr err
                    ElabOk (MkExprsWithRuntime arms eqArms) -> case eqOrig of
                        Refl -> case eqCur of
                            Refl -> case eqArms of
                                Refl -> ElabOk (MkResolvedExprWithRuntime (EObservedCase schema orig cur r arms) Refl)
resolveExprWithRuntime sigEnv sc (SEObservedField sschema scur sterm) = case resolveTy sigEnv sc sschema of
    ElabErr err -> ElabErr err
    ElabOk schema -> case resolveExprWithRuntime sigEnv sc scur of
        ElabErr err -> ElabErr err
        ElabOk (MkResolvedExprWithRuntime cur eqCur) -> case resolveExpr sigEnv sc sterm of
            ElabErr err -> ElabErr err
            ElabOk term -> ElabOk (MkResolvedExprWithRuntime (EObservedField schema cur term) eqCur)
resolveExprWithRuntime sigEnv sc (SEAbsurd sr sco) = case resolveTy sigEnv sc sr of
    ElabErr err -> ElabErr err
    ElabOk r -> case resolveCo sigEnv sc sco of
        ElabErr err -> ElabErr err
        ElabOk c -> ElabOk (MkResolvedExprWithRuntime (EAbsurd r c) Refl)
resolveExprWithRuntime _ _ (SELit lit) = ElabOk (MkResolvedExprWithRuntime (ELit lit) Refl)

--------------------------------------------------------------------------------
-- Closedness, weakening, and named substitution commutation
--------------------------------------------------------------------------------

-- | Evidence that every free runtime variable in @r@ is strictly below @n@.
type ClosedRAt :: Nat -> RTerm -> Type
data ClosedRAt n r where
    CRVar :: LTNat x n -> ClosedRAt n (RVar x)
    CRLam :: ClosedRAt (Succ n) b -> ClosedRAt n (RLam b)
    CRIntAdd :: ClosedRAt n left -> ClosedRAt n right -> ClosedRAt n (RIntAdd w left right)
    CRApp :: ClosedRAt n f -> ClosedRAt n a -> ClosedRAt n (RApp f a)
    CRBox :: ClosedRAt (Succ n) b -> ClosedRAt n (RBox b)
    CRUnbox :: ClosedRAt n e -> ClosedRAt n (RUnbox e)
    CRCoLam :: ClosedRAt (Succ n) b -> ClosedRAt n (RCoLam b)
    CRCoApp :: ClosedRAt n e -> ClosedRAt n (RCoApp e)
    CRCon :: ClosedRsAt n es -> ClosedRAt n (RCon d i ord es)
    CRCase :: ClosedRAt n e -> ClosedRsAt n alts -> ClosedRAt n (RCase e alts)
    CRCaseR :: ClosedRAt n e -> ClosedRsAt n alts -> ClosedRAt n (RCaseR e alts)
    CRLet :: ClosedRAt n e -> ClosedRAt (Succ n) b -> ClosedRAt n (RLet e b)
    CRFix :: ClosedRAt (Succ n) b -> ClosedRAt n (RFix b)
    CRCaseLit :: ClosedRAt n e -> ClosedRsAt (Succ n) arms -> ClosedRAt (Succ n) def -> ClosedRAt n (RCaseLit e keys arms def)
    CRLit :: ClosedRAt n (RLit l)
    CRAbsurd :: ClosedRAt n RAbsurd

type ClosedRsAt :: Nat -> List RTerm -> Type
data ClosedRsAt n rs where
    CRsNil :: ClosedRsAt n []
    CRsCons :: ClosedRAt n r -> ClosedRsAt n rs -> ClosedRsAt n (r : rs)

closedRShift :: foreach (n :: Nat) (r :: RTerm) -> ClosedRAt n r -> shiftRTerm n r :~: r
closedRShift n (RVar x) (CRVar lt) = case shiftVarLt n x lt of Refl -> Refl
closedRShift n (RLam b) (CRLam cb) = case closedRShift (Succ n) b cb of Refl -> Refl
closedRShift n (RIntAdd _ f a) (CRIntAdd cf ca) = case closedRShift n f cf of
    Refl -> case closedRShift n a ca of Refl -> Refl
closedRShift n (RApp f a) (CRApp cf ca) = case closedRShift n f cf of
    Refl -> case closedRShift n a ca of Refl -> Refl
closedRShift n (RBox b) (CRBox cb) = case closedRShift (Succ n) b cb of Refl -> Refl
closedRShift n (RUnbox e) (CRUnbox ce) = case closedRShift n e ce of Refl -> Refl
closedRShift n (RCoLam b) (CRCoLam cb) = case closedRShift (Succ n) b cb of Refl -> Refl
closedRShift n (RCoApp e) (CRCoApp ce) = case closedRShift n e ce of Refl -> Refl
closedRShift n (RCon _ _ _ es) (CRCon ces) = case closedRsShift n es ces of Refl -> Refl
closedRShift n (RCase e alts) (CRCase ce calts) = case closedRShift n e ce of
    Refl -> case closedRsShift n alts calts of Refl -> Refl
closedRShift n (RCaseR e alts) (CRCaseR ce calts) = case closedRShift n e ce of
    Refl -> case closedRsShift n alts calts of Refl -> Refl
closedRShift n (RLet e b) (CRLet ce cb) = case closedRShift n e ce of
    Refl -> case closedRShift (Succ n) b cb of Refl -> Refl
closedRShift n (RFix b) (CRFix cb) = case closedRShift (Succ n) b cb of Refl -> Refl
closedRShift n (RCaseLit e _ arms def) (CRCaseLit ce carms cdef) = case closedRShift n e ce of
    Refl -> case closedRsShift (Succ n) arms carms of
        Refl -> case closedRShift (Succ n) def cdef of Refl -> Refl
closedRShift _ (RLit _) CRLit = Refl
closedRShift _ RAbsurd CRAbsurd = Refl

closedRsShift :: foreach (n :: Nat) (rs :: List RTerm) -> ClosedRsAt n rs -> shiftRTerms n rs :~: rs
closedRsShift _ [] CRsNil = Refl
closedRsShift n (r : rs) (CRsCons cr crs) = case closedRShift n r cr of
    Refl -> case closedRsShift n rs crs of Refl -> Refl

lookupNameIdxBound ::
    foreach (nm :: Name) (idx :: Nat) (sc :: NameScope) (k :: Nat) ->
    lookupNameIdxAcc nm idx sc :~: Just k ->
    LTNat k (addNatS idx (lenNameScope sc))
lookupNameIdxBound _ _ [] _ eq = case eq of {}
lookupNameIdxBound nm idx (Nothing : rest) k eq =
    case addNatSuccR idx (lenNameScope rest) of
        Refl -> lookupNameIdxBound nm (Succ idx) rest k eq
lookupNameIdxBound nm idx (Just x : rest) k eq = case sameName nm x of
    True -> case eq of
        Refl -> case addNatSuccR idx (lenNameScope rest) of
            Refl -> LESucc (leAddR idx (lenNameScope rest))
    False -> case addNatSuccR idx (lenNameScope rest) of
        Refl -> lookupNameIdxBound nm (Succ idx) rest k eq

closedRSubstVar ::
    foreach (c :: Nat) (n :: Nat) (x :: Nat) (s :: RTerm) ->
    LTNat x (Succ n) ->
    LE c n ->
    ClosedRAt n s ->
    ClosedRAt n (substRVar s (thick c x))
closedRSubstVar Zero _ Zero _ _ _ cs = cs
closedRSubstVar Zero _ (Succ x) _ (LESucc lt) _ _ = CRVar lt
closedRSubstVar (Succ _) Zero Zero _ _ le _ = case le of {}
closedRSubstVar (Succ _) (Succ _) Zero _ _ _ _ = CRVar (LESucc LEZero)
closedRSubstVar (Succ _) Zero (Succ _) _ _ le _ = case le of {}
closedRSubstVar (Succ c) (Succ n) (Succ x) s (LESucc lt) (LESucc le) cs =
    case thick c x of
        Nothing -> cs
        Just y -> CRVar (LESucc (thickLtBound c n x y lt le Refl))

thickLtBound ::
    foreach (c :: Nat) (n :: Nat) (x :: Nat) (y :: Nat) ->
    LTNat x (Succ n) ->
    LE c n ->
    thick c x :~: Just y ->
    LTNat y n
thickLtBound Zero _ Zero _ _ _ eq = case eq of {}
thickLtBound Zero _ (Succ _) _ (LESucc lt) _ eq = case eq of Refl -> lt
thickLtBound (Succ _) Zero _ _ _ le _ = case le of {}
thickLtBound (Succ _) (Succ _) Zero _ _ _ eq = case eq of Refl -> LESucc LEZero
thickLtBound (Succ c) (Succ n) (Succ x) y (LESucc lt) (LESucc le) eq = case thick c x of
    Nothing -> case eq of {}
    Just y' -> case eq of Refl -> LESucc (thickLtBound c n x y' lt le Refl)

closedRWeaken :: foreach (n :: Nat) (r :: RTerm) -> ClosedRAt n r -> ClosedRAt (Succ n) r
closedRWeaken _ (RVar _) (CRVar lt) = CRVar (leTransS lt)
closedRWeaken n (RLam b) (CRLam cb) = CRLam (closedRWeaken (Succ n) b cb)
closedRWeaken n (RIntAdd _ f a) (CRIntAdd cf ca) = CRIntAdd (closedRWeaken n f cf) (closedRWeaken n a ca)
closedRWeaken n (RApp f a) (CRApp cf ca) = CRApp (closedRWeaken n f cf) (closedRWeaken n a ca)
closedRWeaken n (RBox b) (CRBox cb) = CRBox (closedRWeaken (Succ n) b cb)
closedRWeaken n (RUnbox e) (CRUnbox ce) = CRUnbox (closedRWeaken n e ce)
closedRWeaken n (RCoLam b) (CRCoLam cb) = CRCoLam (closedRWeaken (Succ n) b cb)
closedRWeaken n (RCoApp e) (CRCoApp ce) = CRCoApp (closedRWeaken n e ce)
closedRWeaken n (RCon _ _ _ es) (CRCon ces) = CRCon (closedRsWeaken n es ces)
closedRWeaken n (RCase e alts) (CRCase ce calts) = CRCase (closedRWeaken n e ce) (closedRsWeaken n alts calts)
closedRWeaken n (RCaseR e alts) (CRCaseR ce calts) = CRCaseR (closedRWeaken n e ce) (closedRsWeaken n alts calts)
closedRWeaken n (RLet e b) (CRLet ce cb) = CRLet (closedRWeaken n e ce) (closedRWeaken (Succ n) b cb)
closedRWeaken n (RFix b) (CRFix cb) = CRFix (closedRWeaken (Succ n) b cb)
closedRWeaken n (RCaseLit e _ arms def) (CRCaseLit ce carms cdef) =
    CRCaseLit (closedRWeaken n e ce) (closedRsWeaken (Succ n) arms carms) (closedRWeaken (Succ n) def cdef)
closedRWeaken _ (RLit _) CRLit = CRLit
closedRWeaken _ RAbsurd CRAbsurd = CRAbsurd

closedRsWeaken :: foreach (n :: Nat) (rs :: List RTerm) -> ClosedRsAt n rs -> ClosedRsAt (Succ n) rs
closedRsWeaken _ [] CRsNil = CRsNil
closedRsWeaken n (r : rs) (CRsCons cr crs) = CRsCons (closedRWeaken n r cr) (closedRsWeaken n rs crs)

leTransS :: LE a b -> LE a (Succ b)
leTransS LEZero = LEZero
leTransS (LESucc le) = LESucc (leTransS le)

shiftVarBound :: foreach (c :: Nat) (n :: Nat) (x :: Nat) -> LTNat x n -> LTNat (shiftVar c x) (Succ n)
shiftVarBound Zero _ _ lt = LESucc lt
shiftVarBound (Succ _) Zero _ lt = case lt of {}
shiftVarBound (Succ _) (Succ _) Zero _ = LESucc LEZero
shiftVarBound (Succ c) (Succ n) (Succ x) (LESucc lt) = LESucc (shiftVarBound c n x lt)

closedRShiftAt :: foreach (c :: Nat) (n :: Nat) (r :: RTerm) -> ClosedRAt n r -> ClosedRAt (Succ n) (shiftRTerm c r)
closedRShiftAt c n (RVar x) (CRVar lt) = CRVar (shiftVarBound c n x lt)
closedRShiftAt c n (RLam b) (CRLam cb) = CRLam (closedRShiftAt (Succ c) (Succ n) b cb)
closedRShiftAt c n (RIntAdd _ f a) (CRIntAdd cf ca) = CRIntAdd (closedRShiftAt c n f cf) (closedRShiftAt c n a ca)
closedRShiftAt c n (RApp f a) (CRApp cf ca) = CRApp (closedRShiftAt c n f cf) (closedRShiftAt c n a ca)
closedRShiftAt c n (RBox b) (CRBox cb) = CRBox (closedRShiftAt (Succ c) (Succ n) b cb)
closedRShiftAt c n (RUnbox e) (CRUnbox ce) = CRUnbox (closedRShiftAt c n e ce)
closedRShiftAt c n (RCoLam b) (CRCoLam cb) = CRCoLam (closedRShiftAt (Succ c) (Succ n) b cb)
closedRShiftAt c n (RCoApp e) (CRCoApp ce) = CRCoApp (closedRShiftAt c n e ce)
closedRShiftAt c n (RCon _ _ _ es) (CRCon ces) = CRCon (closedRsShiftAt c n es ces)
closedRShiftAt c n (RCase e alts) (CRCase ce calts) = CRCase (closedRShiftAt c n e ce) (closedRsShiftAt c n alts calts)
closedRShiftAt c n (RCaseR e alts) (CRCaseR ce calts) = CRCaseR (closedRShiftAt c n e ce) (closedRsShiftAt c n alts calts)
closedRShiftAt c n (RLet e b) (CRLet ce cb) = CRLet (closedRShiftAt c n e ce) (closedRShiftAt (Succ c) (Succ n) b cb)
closedRShiftAt c n (RFix b) (CRFix cb) = CRFix (closedRShiftAt (Succ c) (Succ n) b cb)
closedRShiftAt c n (RCaseLit e _ arms def) (CRCaseLit ce carms cdef) =
    CRCaseLit (closedRShiftAt c n e ce) (closedRsShiftAt (Succ c) (Succ n) arms carms) (closedRShiftAt (Succ c) (Succ n) def cdef)
closedRShiftAt _ _ (RLit _) CRLit = CRLit
closedRShiftAt _ _ RAbsurd CRAbsurd = CRAbsurd

closedRsShiftAt :: foreach (c :: Nat) (n :: Nat) (rs :: List RTerm) -> ClosedRsAt n rs -> ClosedRsAt (Succ n) (shiftRTerms c rs)
closedRsShiftAt _ _ [] CRsNil = CRsNil
closedRsShiftAt c n (r : rs) (CRsCons cr crs) = CRsCons (closedRShiftAt c n r cr) (closedRsShiftAt c n rs crs)

closedRSubstAt ::
    foreach (c :: Nat) (n :: Nat) (s :: RTerm) (r :: RTerm) ->
    LE c n ->
    ClosedRAt n s ->
    ClosedRAt (Succ n) r ->
    ClosedRAt n (substRTerm c s r)
closedRSubstAt c n s (RVar x) le cs (CRVar lt) = closedRSubstVar c n x s lt le cs
closedRSubstAt c n s (RLam b) le cs (CRLam cb) =
    CRLam (closedRSubstAt (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (closedRShiftAt Zero n s cs) cb)
closedRSubstAt c n s (RIntAdd _ f a) le cs (CRIntAdd cf ca) =
    CRIntAdd (closedRSubstAt c n s f le cs cf) (closedRSubstAt c n s a le cs ca)
closedRSubstAt c n s (RApp f a) le cs (CRApp cf ca) =
    CRApp (closedRSubstAt c n s f le cs cf) (closedRSubstAt c n s a le cs ca)
closedRSubstAt c n s (RBox b) le cs (CRBox cb) =
    CRBox (closedRSubstAt (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (closedRShiftAt Zero n s cs) cb)
closedRSubstAt c n s (RUnbox e) le cs (CRUnbox ce) = CRUnbox (closedRSubstAt c n s e le cs ce)
closedRSubstAt c n s (RCoLam b) le cs (CRCoLam cb) =
    CRCoLam (closedRSubstAt (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (closedRShiftAt Zero n s cs) cb)
closedRSubstAt c n s (RCoApp e) le cs (CRCoApp ce) = CRCoApp (closedRSubstAt c n s e le cs ce)
closedRSubstAt c n s (RCon _ _ _ es) le cs (CRCon ces) = CRCon (closedRsSubstAt c n s es le cs ces)
closedRSubstAt c n s (RCase e alts) le cs (CRCase ce calts) =
    CRCase (closedRSubstAt c n s e le cs ce) (closedRsSubstAt c n s alts le cs calts)
closedRSubstAt c n s (RCaseR e alts) le cs (CRCaseR ce calts) =
    CRCaseR (closedRSubstAt c n s e le cs ce) (closedRsSubstAt c n s alts le cs calts)
closedRSubstAt c n s (RLet e b) le cs (CRLet ce cb) =
    CRLet (closedRSubstAt c n s e le cs ce) (closedRSubstAt (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (closedRShiftAt Zero n s cs) cb)
closedRSubstAt c n s (RFix b) le cs (CRFix cb) =
    CRFix (closedRSubstAt (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (closedRShiftAt Zero n s cs) cb)
closedRSubstAt c n s (RCaseLit e _ arms def) le cs (CRCaseLit ce carms cdef) =
    CRCaseLit
        (closedRSubstAt c n s e le cs ce)
        (closedRsSubstAt (Succ c) (Succ n) (shiftRTerm Zero s) arms (LESucc le) (closedRShiftAt Zero n s cs) carms)
        (closedRSubstAt (Succ c) (Succ n) (shiftRTerm Zero s) def (LESucc le) (closedRShiftAt Zero n s cs) cdef)
closedRSubstAt _ _ _ (RLit _) _ _ CRLit = CRLit
closedRSubstAt _ _ _ RAbsurd _ _ CRAbsurd = CRAbsurd

closedRsSubstAt ::
    foreach (c :: Nat) (n :: Nat) (s :: RTerm) (rs :: List RTerm) ->
    LE c n ->
    ClosedRAt n s ->
    ClosedRsAt (Succ n) rs ->
    ClosedRsAt n (substRTerms c s rs)
closedRsSubstAt _ _ _ [] _ _ CRsNil = CRsNil
closedRsSubstAt c n s (r : rs) le cs (CRsCons cr crs) =
    CRsCons (closedRSubstAt c n s r le cs cr) (closedRsSubstAt c n s rs le cs crs)

closedRZeroTo :: foreach (n :: Nat) (r :: RTerm) -> ClosedRAt Zero r -> ClosedRAt n r
closedRZeroTo Zero _ cr = cr
closedRZeroTo (Succ n) r cr = closedRWeaken n r (closedRZeroTo n r cr)

type ClosedRuntimeAlts :: Nat -> List RuntimeAlt -> Type
data ClosedRuntimeAlts n xs where
    CRANil :: ClosedRuntimeAlts n []
    CRACons :: ClosedRAt n r -> ClosedRuntimeAlts n xs -> ClosedRuntimeAlts n (MkRuntimeAlt nm r : xs)

findRuntimeAltClosed ::
    foreach (n :: Nat) (nm :: Name) (xs :: List RuntimeAlt) (r :: RTerm) ->
    ClosedRuntimeAlts n xs ->
    findRuntimeAlt nm xs :~: Just r ->
    ClosedRAt n r
findRuntimeAltClosed _ _ [] _ CRANil eq = case eq of {}
findRuntimeAltClosed n nm (MkRuntimeAlt cname _ : rest) r (CRACons cr crs) eq = case sameName nm cname of
    True -> case eq of Refl -> cr
    False -> findRuntimeAltClosed n nm rest r crs eq

orderRuntimeAltsClosed ::
    foreach (n :: Nat) (cnames :: List Name) (xs :: List RuntimeAlt) (alts :: List RTerm) ->
    ClosedRuntimeAlts n xs ->
    orderRuntimeAltsAcc cnames xs :~: Just alts ->
    ClosedRsAt n alts
orderRuntimeAltsClosed _ [] _ _ _ eq = case eq of Refl -> CRsNil
orderRuntimeAltsClosed n (cname : cnames) xs alts cxs eq = case findRuntimeAlt cname xs of
    Nothing -> case eq of {}
    Just r -> case orderRuntimeAltsAcc cnames xs of
        Nothing -> case eq of {}
        Just rest -> case eq of
            Refl -> CRsCons (findRuntimeAltClosed n cname xs r cxs Refl) (orderRuntimeAltsClosed n cnames xs rest cxs Refl)

wrapAltClosed ::
    foreach (slots :: List Slot) (sc :: NameScope) (bs :: List Name) (bodySc :: NameScope) (bodyR :: RTerm) ->
    extendAltNameScope slots sc bs :~: Just bodySc ->
    ClosedRAt (lenNameScope bodySc) bodyR ->
    ClosedRAt (lenNameScope sc) (wrapRuntimeAltBody slots bodyR)
wrapAltClosed [] _ [] _ _ eq cb = case eq of Refl -> cb
wrapAltClosed (SEx _ : slots) sc (b : bs) bodySc bodyR eq cb =
    CRBox (wrapAltClosed slots (Just b : sc) bs bodySc bodyR eq cb)
wrapAltClosed (SEq _ : slots) sc (b : bs) bodySc bodyR eq cb =
    CRCoLam (wrapAltClosed slots (Just b : sc) bs bodySc bodyR eq cb)
wrapAltClosed (SEqR _ : slots) sc (b : bs) bodySc bodyR eq cb =
    CRCoLam (wrapAltClosed slots (Just b : sc) bs bodySc bodyR eq cb)
wrapAltClosed (SSizeOrd _ _ _ _ : slots) sc (b : bs) bodySc bodyR eq cb =
    CRCoLam (wrapAltClosed slots (Just b : sc) bs bodySc bodyR eq cb)
wrapAltClosed (SPrimField _ : slots) sc (b : bs) bodySc bodyR eq cb =
    CRLam (wrapAltClosed slots (Just b : sc) bs bodySc bodyR eq cb)
wrapAltClosed (SField _ _ : slots) sc (b : bs) bodySc bodyR eq cb =
    CRLam (wrapAltClosed slots (Just b : sc) bs bodySc bodyR eq cb)
wrapAltClosed [] _ (_ : _) _ _ eq _ = case eq of {}
wrapAltClosed (_ : _) _ [] _ _ eq _ = case eq of {}

wrapAltRClosed ::
    foreach (fs :: List VanillaField) (sc :: NameScope) (bs :: List Name) (eqNm :: Name) (bodySc :: NameScope) (bodyR :: RTerm) ->
    extendAltRNameScope fs sc bs eqNm :~: Just bodySc ->
    ClosedRAt (lenNameScope bodySc) bodyR ->
    ClosedRAt (lenNameScope sc) (wrapRuntimeAltRBody fs bodyR)
wrapAltRClosed [] _ [] _ _ _ eq cb = case eq of Refl -> CRCoLam cb
wrapAltRClosed (_ : fs) sc (b : bs) eqNm bodySc bodyR eq cb =
    CRLam (wrapAltRClosed fs (Just b : sc) bs eqNm bodySc bodyR eq cb)
wrapAltRClosed [] _ (_ : _) _ _ _ eq _ = case eq of {}
wrapAltRClosed (_ : _) _ [] _ _ _ eq _ = case eq of {}

runtimeConArgsClosed ::
    foreach (sigEnv :: SigEnv) (sc :: NameScope) (tags :: List SlotTag) (sargs :: List SConArg) (es :: List RTerm) ->
    runtimeConArgs sigEnv sc tags sargs :~: Just es ->
    ClosedRsAt (lenNameScope sc) es
runtimeConArgsClosed _ _ [] [] _ eq = case eq of Refl -> CRsNil
runtimeConArgsClosed sigEnv sc (TagTy : tags) (SArgTy _ : args) es eq = runtimeConArgsClosed sigEnv sc tags args es eq
runtimeConArgsClosed sigEnv sc (TagTyK : tags) (SArgTy _ : args) es eq = runtimeConArgsClosed sigEnv sc tags args es eq
runtimeConArgsClosed sigEnv sc (TagTyArr : tags) (SArgTy _ : args) es eq = runtimeConArgsClosed sigEnv sc tags args es eq
runtimeConArgsClosed sigEnv sc (TagCo : tags) (SArgCo _ : args) es eq = runtimeConArgsClosed sigEnv sc tags args es eq
runtimeConArgsClosed sigEnv sc (TagCo : tags) (SArgRCo _ : args) es eq = runtimeConArgsClosed sigEnv sc tags args es eq
runtimeConArgsClosed sigEnv sc (TagTm : tags) (SArgTm se : args) _ eq = case runtimeResolve sigEnv sc se of
    Nothing -> case eq of {}
    Just r -> case runtimeConArgs sigEnv sc tags args of
        Nothing -> case eq of {}
        Just rs -> case eq of
            Refl -> CRsCons (runtimeResolveClosed sigEnv sc se r Refl) (runtimeConArgsClosed sigEnv sc tags args rs Refl)
runtimeConArgsClosed sigEnv sc (TagPrim : tags) (SArgTm se : args) _ eq = case runtimeResolve sigEnv sc se of
    Nothing -> case eq of {}
    Just r -> case runtimeConArgs sigEnv sc tags args of
        Nothing -> case eq of {}
        Just rs -> case eq of
            Refl -> CRsCons (runtimeResolveClosed sigEnv sc se r Refl) (runtimeConArgsClosed sigEnv sc tags args rs Refl)
runtimeConArgsClosed _ _ [] (_ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTy : _) [] _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTy : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTy : _) (SArgRCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTy : _) (SArgTm _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTyK : _) [] _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTyK : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTyK : _) (SArgRCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTyK : _) (SArgTm _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTyArr : _) [] _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTyArr : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTyArr : _) (SArgRCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTyArr : _) (SArgTm _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagCo : _) [] _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagCo : _) (SArgTy _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagCo : _) (SArgTm _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTm : _) [] _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTm : _) (SArgTy _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTm : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagTm : _) (SArgRCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagPrim : _) [] _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagPrim : _) (SArgTy _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagPrim : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsClosed _ _ (TagPrim : _) (SArgRCo _ : _) _ eq = case eq of {}

runtimeAltsClosed ::
    foreach (sigEnv :: SigEnv) (sc :: NameScope) (cnames :: List Name) (cs :: List Con) (salts :: List SAlt) (xs :: List RuntimeAlt) ->
    runtimeAlts sigEnv sc cnames cs salts :~: Just xs ->
    ClosedRuntimeAlts (lenNameScope sc) xs
runtimeAltsClosed _ _ _ _ [] _ eq = case eq of Refl -> CRANil
runtimeAltsClosed sigEnv sc cnames cs (SAlt cname binders body : rest) _ eq =
    case findConSpec cname Zero cnames cs of
        Nothing -> case eq of {}
        Just (MkConSpec _ slots) -> case extendAltNameScope slots sc binders of
            Nothing -> case eq of {}
            Just bodySc -> case runtimeResolve sigEnv bodySc body of
                Nothing -> case eq of {}
                Just bodyR -> case runtimeAlts sigEnv sc cnames cs rest of
                    Nothing -> case eq of {}
                    Just more -> case eq of
                        Refl ->
                            CRACons
                                (wrapAltClosed slots sc binders bodySc bodyR Refl (runtimeResolveClosed sigEnv bodySc body bodyR Refl))
                                (runtimeAltsClosed sigEnv sc cnames cs rest more Refl)

runtimeAltRsClosed ::
    foreach (sigEnv :: SigEnv) (sc :: NameScope) (cnames :: List Name) (cs :: List Con) (salts :: List SAltR) (xs :: List RuntimeAlt) ->
    runtimeAltRs sigEnv sc cnames cs salts :~: Just xs ->
    ClosedRuntimeAlts (lenNameScope sc) xs
runtimeAltRsClosed _ _ _ _ [] _ eq = case eq of Refl -> CRANil
runtimeAltRsClosed sigEnv sc cnames cs (SAltR cname binders eqNm body : rest) _ eq =
    case findConSpec cname Zero cnames cs of
        Nothing -> case eq of {}
        Just (MkConSpec _ slots) -> case extractVanillaFields slots of
            Nothing -> case eq of {}
            Just fts -> case extendAltRNameScope fts sc binders eqNm of
                Nothing -> case eq of {}
                Just bodySc -> case runtimeResolve sigEnv bodySc body of
                    Nothing -> case eq of {}
                    Just bodyR -> case runtimeAltRs sigEnv sc cnames cs rest of
                        Nothing -> case eq of {}
                        Just more -> case eq of
                            Refl ->
                                CRACons
                                    (wrapAltRClosed fts sc binders eqNm bodySc bodyR Refl (runtimeResolveClosed sigEnv bodySc body bodyR Refl))
                                    (runtimeAltRsClosed sigEnv sc cnames cs rest more Refl)

runtimeExprsClosed ::
    foreach (sigEnv :: SigEnv) (sc :: NameScope) (ses :: List SExpr) (rs :: List RTerm) ->
    runtimeExprs sigEnv sc ses :~: Just rs ->
    ClosedRsAt (lenNameScope sc) rs
runtimeExprsClosed _ _ [] _ eq = case eq of Refl -> CRsNil
runtimeExprsClosed sigEnv sc (se : rest) _ eq = case runtimeResolve sigEnv sc se of
    Nothing -> case eq of {}
    Just r -> case runtimeExprs sigEnv sc rest of
        Nothing -> case eq of {}
        Just rs -> case eq of
            Refl -> CRsCons (runtimeResolveClosed sigEnv sc se r Refl) (runtimeExprsClosed sigEnv sc rest rs Refl)

runtimeLitAltsClosed ::
    foreach (sigEnv :: SigEnv) (sc :: NameScope) (slalts :: List SLitAlt) (rs :: List RTerm) ->
    runtimeLitAlts sigEnv sc slalts :~: Just rs ->
    ClosedRsAt (Succ (lenNameScope sc)) rs
runtimeLitAltsClosed _ _ [] _ eq = case eq of Refl -> CRsNil
runtimeLitAltsClosed sigEnv sc (SLitAlt _ nm sbody : rest) _ eq =
    case runtimeResolve sigEnv (Just nm : sc) sbody of
        Nothing -> case eq of {}
        Just r -> case runtimeLitAlts sigEnv sc rest of
            Nothing -> case eq of {}
            Just rs -> case eq of
                Refl -> CRsCons (runtimeResolveClosed sigEnv (Just nm : sc) sbody r Refl) (runtimeLitAltsClosed sigEnv sc rest rs Refl)

runtimeResolveClosed ::
    foreach (sigEnv :: SigEnv) (sc :: NameScope) (se :: SExpr) (r :: RTerm) ->
    runtimeResolve sigEnv sc se :~: Just r ->
    ClosedRAt (lenNameScope sc) r
runtimeResolveClosed _ sc (SEVar nm) _ eq = case lookupNameIdx nm sc of
    Nothing -> case eq of {}
    Just idx -> case eq of Refl -> CRVar (lookupNameIdxBound nm Zero sc idx Refl)
runtimeResolveClosed _ _ (SEMatch _) _ eq = case eq of Refl -> CRCon CRsNil
runtimeResolveClosed _ _ SEMultOne _ eq = case eq of Refl -> CRCon CRsNil
runtimeResolveClosed _ _ SEMultMany _ eq = case eq of Refl -> CRCon CRsNil
runtimeResolveClosed sigEnv sc (SEMultMul se1 se2) _ eq = case runtimeResolve sigEnv sc se1 of
    Nothing -> case eq of {}
    Just r1 -> case runtimeResolve sigEnv sc se2 of
        Nothing -> case eq of {}
        Just r2 -> case eq of
            Refl -> CRCon (CRsCons (runtimeResolveClosed sigEnv sc se1 r1 Refl) (CRsCons (runtimeResolveClosed sigEnv sc se2 r2 Refl) CRsNil))
runtimeResolveClosed sigEnv sc (SELam _ nm _ sb) _ eq = case runtimeResolve sigEnv (Just nm : sc) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> CRLam (runtimeResolveClosed sigEnv (Just nm : sc) sb b Refl)
runtimeResolveClosed sigEnv sc (SELamR _ _ nm _ sb) _ eq = case runtimeResolve sigEnv (Just nm : sc) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> CRLam (runtimeResolveClosed sigEnv (Just nm : sc) sb b Refl)
runtimeResolveClosed sigEnv sc (SEIntAdd _ sf sa) _ eq = case runtimeResolve sigEnv sc sf of
    Nothing -> case eq of {}
    Just f -> case runtimeResolve sigEnv sc sa of
        Nothing -> case eq of {}
        Just a -> case eq of
            Refl -> CRIntAdd (runtimeResolveClosed sigEnv sc sf f Refl) (runtimeResolveClosed sigEnv sc sa a Refl)
runtimeResolveClosed sigEnv sc (SESolo sf) _ eq = case runtimeResolve sigEnv sc sf of
    Nothing -> case eq of {}
    Just field -> case eq of
        Refl -> CRLam (CRApp (CRVar (LESucc LEZero)) (closedRShiftAt Zero (lenNameScope sc) field (runtimeResolveClosed sigEnv sc sf field Refl)))
runtimeResolveClosed sigEnv sc (SECaseSolo sf sa) _ eq = case runtimeResolve sigEnv sc sf of
    Nothing -> case eq of {}
    Just f -> case runtimeResolve sigEnv sc sa of
        Nothing -> case eq of {}
        Just a -> case eq of
            Refl -> CRApp (runtimeResolveClosed sigEnv sc sf f Refl) (runtimeResolveClosed sigEnv sc sa a Refl)
runtimeResolveClosed sigEnv sc (SEApp sf sa) _ eq = case runtimeResolve sigEnv sc sf of
    Nothing -> case eq of {}
    Just f -> case runtimeResolve sigEnv sc sa of
        Nothing -> case eq of {}
        Just a -> case eq of
            Refl -> CRApp (runtimeResolveClosed sigEnv sc sf f Refl) (runtimeResolveClosed sigEnv sc sa a Refl)
runtimeResolveClosed sigEnv sc (SETLam nm _ sb) _ eq = case runtimeResolve sigEnv (Just nm : sc) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> CRBox (runtimeResolveClosed sigEnv (Just nm : sc) sb b Refl)
runtimeResolveClosed sigEnv sc (SETApp se _) _ eq = case runtimeResolve sigEnv sc se of
    Nothing -> case eq of {}
    Just e -> case eq of Refl -> CRUnbox (runtimeResolveClosed sigEnv sc se e Refl)
runtimeResolveClosed sigEnv sc (SECoLam mnm _ _ sb) _ eq = case runtimeResolve sigEnv (mnm : sc) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> CRCoLam (runtimeResolveClosed sigEnv (mnm : sc) sb b Refl)
runtimeResolveClosed sigEnv sc (SECoLamR mnm _ _ sb) _ eq = case runtimeResolve sigEnv (mnm : sc) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> CRCoLam (runtimeResolveClosed sigEnv (mnm : sc) sb b Refl)
runtimeResolveClosed sigEnv sc (SECoApp se _) _ eq = case runtimeResolve sigEnv sc se of
    Nothing -> case eq of {}
    Just e -> case eq of Refl -> CRCoApp (runtimeResolveClosed sigEnv sc se e Refl)
runtimeResolveClosed sigEnv sc (SECoAppR se _) _ eq = case runtimeResolve sigEnv sc se of
    Nothing -> case eq of {}
    Just e -> case eq of Refl -> CRCoApp (runtimeResolveClosed sigEnv sc se e Refl)
runtimeResolveClosed sigEnv sc (SECast se _) r eq = runtimeResolveClosed sigEnv sc se r eq
runtimeResolveClosed sigEnv sc (SECastR se _) r eq = runtimeResolveClosed sigEnv sc se r eq
runtimeResolveClosed sigEnv sc (SESubMult se _) r eq = runtimeResolveClosed sigEnv sc se r eq
runtimeResolveClosed sigEnv sc (SECon cname _ sargs) _ eq =
    case inspect (lookupConMeta cname) (rawCons (sigEnvRaw sigEnv)) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just (MkConMeta _ _ _ True _)) Refl -> case eq of {}
        Reveal (Just (MkConMeta _ _ _ False tags)) Refl -> case inspect (runtimeConArgs sigEnv sc tags) sargs of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just es) Refl -> case eq of Refl -> CRCon (runtimeConArgsClosed sigEnv sc tags sargs es Refl)
runtimeResolveClosed sigEnv sc (SENewWrap _ _ se) r eq = runtimeResolveClosed sigEnv sc se r eq
runtimeResolveClosed sigEnv sc (SENewUnwrap _ _ se) r eq = runtimeResolveClosed sigEnv sc se r eq
runtimeResolveClosed sigEnv sc (SECase _ sscrut sscrutTy _ salts) _ eq =
    case inspect (runtimeResolve sigEnv sc) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAlts sigEnv sc cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (checkUniqueRuntime []) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just CheckOk) Refl -> case inspect (orderRuntimeAltsAcc cnames) resolved of
                                Reveal Nothing Refl -> case eq of {}
                                Reveal (Just alts) Refl -> case eq of
                                    Refl ->
                                        CRCase
                                            (runtimeResolveClosed sigEnv sc sscrut scrut Refl)
                                            (orderRuntimeAltsClosed (lenNameScope sc) cnames resolved alts (runtimeAltsClosed sigEnv sc cnames cs salts resolved Refl) Refl)
runtimeResolveClosed sigEnv sc (SECaseR _ sscrut sscrutTy _ salts) _ eq =
    case inspect (runtimeResolve sigEnv sc) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAltRs sigEnv sc cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (checkUniqueRuntime []) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just CheckOk) Refl -> case inspect (orderRuntimeAltsAcc cnames) resolved of
                                Reveal Nothing Refl -> case eq of {}
                                Reveal (Just alts) Refl -> case eq of
                                    Refl ->
                                        CRCaseR
                                            (runtimeResolveClosed sigEnv sc sscrut scrut Refl)
                                            (orderRuntimeAltsClosed (lenNameScope sc) cnames resolved alts (runtimeAltRsClosed sigEnv sc cnames cs salts resolved Refl) Refl)
runtimeResolveClosed sigEnv sc (SECaseRaw _ _ sscrut _ salts) _ eq = case runtimeResolve sigEnv sc sscrut of
    Nothing -> case eq of {}
    Just scrut -> case runtimeExprs sigEnv sc salts of
        Nothing -> case eq of {}
        Just alts -> case eq of
            Refl -> CRCase (runtimeResolveClosed sigEnv sc sscrut scrut Refl) (runtimeExprsClosed sigEnv sc salts alts Refl)
runtimeResolveClosed sigEnv sc (SECaseRRaw _ _ _ sscrut _ _ salts) _ eq = case runtimeResolve sigEnv sc sscrut of
    Nothing -> case eq of {}
    Just scrut -> case runtimeExprs sigEnv sc salts of
        Nothing -> case eq of {}
        Just alts -> case eq of
            Refl -> CRCaseR (runtimeResolveClosed sigEnv sc sscrut scrut Refl) (runtimeExprsClosed sigEnv sc salts alts Refl)
runtimeResolveClosed sigEnv sc (SECaseMatch sscrut _ sm su) _ eq = case runtimeResolve sigEnv sc sscrut of
    Nothing -> case eq of {}
    Just scrut -> case runtimeResolve sigEnv sc sm of
        Nothing -> case eq of {}
        Just m -> case runtimeResolve sigEnv sc su of
            Nothing -> case eq of {}
            Just u -> case eq of
                Refl ->
                    CRCase
                        (runtimeResolveClosed sigEnv sc sscrut scrut Refl)
                        (CRsCons (runtimeResolveClosed sigEnv sc sm m Refl) (CRsCons (runtimeResolveClosed sigEnv sc su u Refl) CRsNil))
runtimeResolveClosed sigEnv sc (SECaseLit sscrut _ slalts defNm sdef) _ eq = case runtimeResolve sigEnv sc sscrut of
    Nothing -> case eq of {}
    Just scrut -> case runtimeLitAlts sigEnv sc slalts of
        Nothing -> case eq of {}
        Just arms -> case runtimeResolve sigEnv (Just defNm : sc) sdef of
            Nothing -> case eq of {}
            Just def -> case eq of
                Refl ->
                    CRCaseLit
                        (runtimeResolveClosed sigEnv sc sscrut scrut Refl)
                        (runtimeLitAltsClosed sigEnv sc slalts arms Refl)
                        (runtimeResolveClosed sigEnv (Just defNm : sc) sdef def Refl)
runtimeResolveClosed sigEnv sc (SELet _ nm _ se1 se2) _ eq = case runtimeResolve sigEnv sc se1 of
    Nothing -> case eq of {}
    Just e1 -> case runtimeResolve sigEnv (Just nm : sc) se2 of
        Nothing -> case eq of {}
        Just e2 -> case eq of
            Refl -> CRLet (runtimeResolveClosed sigEnv sc se1 e1 Refl) (runtimeResolveClosed sigEnv (Just nm : sc) se2 e2 Refl)
runtimeResolveClosed sigEnv sc (SEFix nm _ sb) _ eq = case runtimeResolve sigEnv (Just nm : sc) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> CRFix (runtimeResolveClosed sigEnv (Just nm : sc) sb b Refl)
runtimeResolveClosed sigEnv sc (SEPack _ _ se) r eq = runtimeResolveClosed sigEnv sc se r eq
runtimeResolveClosed sigEnv sc (SEUnpack _ wnm xnm _ sp _ sbody) _ eq = case runtimeResolve sigEnv sc sp of
    Nothing -> case eq of {}
    Just p -> case runtimeResolve sigEnv (Just xnm : Just wnm : sc) sbody of
        Nothing -> case eq of {}
        Just body -> case eq of
            Refl ->
                CRLet
                    (runtimeResolveClosed sigEnv sc sp p Refl)
                    (closedRSubstAt (Succ Zero) (Succ (lenNameScope sc)) RAbsurd body (LESucc LEZero) CRAbsurd (runtimeResolveClosed sigEnv (Just xnm : Just wnm : sc) sbody body Refl))
runtimeResolveClosed sigEnv sc (SEUnpackPack _ wnm xnm _ _ spayload sbody) _ eq = case runtimeResolve sigEnv sc spayload of
    Nothing -> case eq of {}
    Just p -> case runtimeResolve sigEnv (Just xnm : Just wnm : sc) sbody of
        Nothing -> case eq of {}
        Just body -> case eq of
            Refl ->
                CRLet
                    (runtimeResolveClosed sigEnv sc spayload p Refl)
                    (closedRSubstAt (Succ Zero) (Succ (lenNameScope sc)) RAbsurd body (LESucc LEZero) CRAbsurd (runtimeResolveClosed sigEnv (Just xnm : Just wnm : sc) sbody body Refl))
runtimeResolveClosed sigEnv sc (SEUnpackCase wnm _ spkg _ sarms) _ eq = case runtimeResolve sigEnv sc spkg of
    Nothing -> case eq of {}
    Just p -> case runtimeExprs sigEnv (Just wnm : sc) sarms of
        Nothing -> case eq of {}
        Just arms -> case eq of
            Refl ->
                CRCase
                    (runtimeResolveClosed sigEnv sc spkg p Refl)
                    (closedRsSubstAt Zero (lenNameScope sc) RAbsurd arms LEZero CRAbsurd (runtimeExprsClosed sigEnv (Just wnm : sc) sarms arms Refl))
runtimeResolveClosed sigEnv sc (SEUnpackNested w1 w2 _ spkg _ sarms) _ eq = case runtimeResolve sigEnv sc spkg of
    Nothing -> case eq of {}
    Just p -> case runtimeExprs sigEnv (Just w2 : Just w1 : sc) sarms of
        Nothing -> case eq of {}
        Just arms -> case eq of
            Refl ->
                CRCase
                    (runtimeResolveClosed sigEnv sc spkg p Refl)
                    ( closedRsSubstAt
                        Zero
                        (lenNameScope sc)
                        RAbsurd
                        (substRTerms (Succ Zero) RAbsurd arms)
                        LEZero
                        CRAbsurd
                        (closedRsSubstAt (Succ Zero) (Succ (lenNameScope sc)) RAbsurd arms (LESucc LEZero) CRAbsurd (runtimeExprsClosed sigEnv (Just w2 : Just w1 : sc) sarms arms Refl))
                    )
runtimeResolveClosed sigEnv sc (SEPrivateField _ _ scur) r eq = runtimeResolveClosed sigEnv sc scur r eq
runtimeResolveClosed sigEnv sc (SEObservedCase wnm onm _ sorig scur _ sarms) _ eq = case runtimeResolve sigEnv sc sorig of
    Nothing -> case eq of {}
    Just orig -> case runtimeResolve sigEnv sc scur of
        Nothing -> case eq of {}
        Just cur -> case runtimeExprs sigEnv (Just onm : Just wnm : sc) sarms of
            Nothing -> case eq of {}
            Just arms -> case eq of
                Refl ->
                    CRCase
                        (runtimeResolveClosed sigEnv sc scur cur Refl)
                        ( closedRsSubstAt
                            Zero
                            (lenNameScope sc)
                            orig
                            (substRTerms (Succ Zero) RAbsurd arms)
                            LEZero
                            (runtimeResolveClosed sigEnv sc sorig orig Refl)
                            (closedRsSubstAt (Succ Zero) (Succ (lenNameScope sc)) RAbsurd arms (LESucc LEZero) CRAbsurd (runtimeExprsClosed sigEnv (Just onm : Just wnm : sc) sarms arms Refl))
                        )
runtimeResolveClosed sigEnv sc (SEObservedField _ scur _) r eq = runtimeResolveClosed sigEnv sc scur r eq
runtimeResolveClosed _ _ (SEAbsurd _ _) _ eq = case eq of Refl -> CRAbsurd
runtimeResolveClosed _ _ (SELit _) _ eq = case eq of Refl -> CRLit

-- | Appending outer scope entries preserves an already-successful lookup.
lookupWeakenRight ::
    foreach (nm :: Name) (idx :: Nat) (sc1 :: NameScope) (sc2 :: NameScope) (k :: Nat) ->
    lookupNameIdxAcc nm idx sc1 :~: Just k ->
    lookupNameIdxAcc nm idx (appendNameScope sc1 sc2) :~: Just k
lookupWeakenRight _ _ [] _ _ eq = case eq of {}
lookupWeakenRight nm idx (Nothing : rest) sc2 k eq = lookupWeakenRight nm (Succ idx) rest sc2 k eq
lookupWeakenRight nm idx (Just x : rest) sc2 k eq = case sameName nm x of
    True -> eq
    False -> lookupWeakenRight nm (Succ idx) rest sc2 k eq

extendAltAppend ::
    foreach (slots :: List Slot) (sc1 :: NameScope) (sc2 :: NameScope) (bs :: List Name) (bodySc :: NameScope) ->
    extendAltNameScope slots sc1 bs :~: Just bodySc ->
    extendAltNameScope slots (appendNameScope sc1 sc2) bs :~: Just (appendNameScope bodySc sc2)
extendAltAppend [] _ _ [] _ eq = case eq of Refl -> Refl
extendAltAppend (_ : slots) sc1 sc2 (b : bs) bodySc eq =
    extendAltAppend slots (Just b : sc1) sc2 bs bodySc eq
extendAltAppend [] _ _ (_ : _) _ eq = case eq of {}
extendAltAppend (_ : _) _ _ [] _ eq = case eq of {}

extendAltRAppend ::
    foreach (fs :: List VanillaField) (sc1 :: NameScope) (sc2 :: NameScope) (bs :: List Name) (eqNm :: Name) (bodySc :: NameScope) ->
    extendAltRNameScope fs sc1 bs eqNm :~: Just bodySc ->
    extendAltRNameScope fs (appendNameScope sc1 sc2) bs eqNm :~: Just (appendNameScope bodySc sc2)
extendAltRAppend [] _ _ [] _ _ eq = case eq of Refl -> Refl
extendAltRAppend (_ : fs) sc1 sc2 (b : bs) eqNm bodySc eq =
    extendAltRAppend fs (Just b : sc1) sc2 bs eqNm bodySc eq
extendAltRAppend [] _ _ (_ : _) _ _ eq = case eq of {}
extendAltRAppend (_ : _) _ _ [] _ _ eq = case eq of {}

runtimeConArgsWeakenRight ::
    foreach (sigEnv :: SigEnv) (sc1 :: NameScope) (sc2 :: NameScope) (tags :: List SlotTag) (sargs :: List SConArg) (es :: List RTerm) ->
    runtimeConArgs sigEnv sc1 tags sargs :~: Just es ->
    runtimeConArgs sigEnv (appendNameScope sc1 sc2) tags sargs :~: Just es
runtimeConArgsWeakenRight _ _ _ [] [] _ eq = eq
runtimeConArgsWeakenRight sigEnv sc1 sc2 (TagTy : tags) (SArgTy _ : args) es eq = runtimeConArgsWeakenRight sigEnv sc1 sc2 tags args es eq
runtimeConArgsWeakenRight sigEnv sc1 sc2 (TagTyK : tags) (SArgTy _ : args) es eq = runtimeConArgsWeakenRight sigEnv sc1 sc2 tags args es eq
runtimeConArgsWeakenRight sigEnv sc1 sc2 (TagTyArr : tags) (SArgTy _ : args) es eq = runtimeConArgsWeakenRight sigEnv sc1 sc2 tags args es eq
runtimeConArgsWeakenRight sigEnv sc1 sc2 (TagCo : tags) (SArgCo _ : args) es eq = runtimeConArgsWeakenRight sigEnv sc1 sc2 tags args es eq
runtimeConArgsWeakenRight sigEnv sc1 sc2 (TagCo : tags) (SArgRCo _ : args) es eq = runtimeConArgsWeakenRight sigEnv sc1 sc2 tags args es eq
runtimeConArgsWeakenRight sigEnv sc1 sc2 (TagTm : tags) (SArgTm se : args) _ eq = case runtimeResolve sigEnv sc1 se of
    Nothing -> case eq of {}
    Just r -> case runtimeConArgs sigEnv sc1 tags args of
        Nothing -> case eq of {}
        Just rs -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se r Refl of
                Refl -> case runtimeConArgsWeakenRight sigEnv sc1 sc2 tags args rs Refl of Refl -> Refl
runtimeConArgsWeakenRight sigEnv sc1 sc2 (TagPrim : tags) (SArgTm se : args) _ eq = case runtimeResolve sigEnv sc1 se of
    Nothing -> case eq of {}
    Just r -> case runtimeConArgs sigEnv sc1 tags args of
        Nothing -> case eq of {}
        Just rs -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se r Refl of
                Refl -> case runtimeConArgsWeakenRight sigEnv sc1 sc2 tags args rs Refl of Refl -> Refl
runtimeConArgsWeakenRight _ _ _ [] (_ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTy : _) [] _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTy : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTy : _) (SArgRCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTy : _) (SArgTm _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTyK : _) [] _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTyK : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTyK : _) (SArgRCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTyK : _) (SArgTm _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTyArr : _) [] _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTyArr : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTyArr : _) (SArgRCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTyArr : _) (SArgTm _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagCo : _) [] _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagCo : _) (SArgTy _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagCo : _) (SArgTm _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTm : _) [] _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTm : _) (SArgTy _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTm : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagTm : _) (SArgRCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagPrim : _) [] _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagPrim : _) (SArgTy _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagPrim : _) (SArgCo _ : _) _ eq = case eq of {}
runtimeConArgsWeakenRight _ _ _ (TagPrim : _) (SArgRCo _ : _) _ eq = case eq of {}

runtimeAltsWeakenRight ::
    foreach (sigEnv :: SigEnv) (sc1 :: NameScope) (sc2 :: NameScope) (cnames :: List Name) (cs :: List Con) (salts :: List SAlt) (xs :: List RuntimeAlt) ->
    runtimeAlts sigEnv sc1 cnames cs salts :~: Just xs ->
    runtimeAlts sigEnv (appendNameScope sc1 sc2) cnames cs salts :~: Just xs
runtimeAltsWeakenRight _ _ _ _ _ [] _ eq = eq
runtimeAltsWeakenRight sigEnv sc1 sc2 cnames cs (SAlt cname binders body : rest) _ eq =
    case findConSpec cname Zero cnames cs of
        Nothing -> case eq of {}
        Just (MkConSpec _ slots) -> case extendAltNameScope slots sc1 binders of
            Nothing -> case eq of {}
            Just bodySc -> case runtimeResolve sigEnv bodySc body of
                Nothing -> case eq of {}
                Just bodyR -> case runtimeAlts sigEnv sc1 cnames cs rest of
                    Nothing -> case eq of {}
                    Just more -> case eq of
                        Refl -> case extendAltAppend slots sc1 sc2 binders bodySc Refl of
                            Refl -> case runtimeResolveWeakenRight sigEnv bodySc sc2 body bodyR Refl of
                                Refl -> case runtimeAltsWeakenRight sigEnv sc1 sc2 cnames cs rest more Refl of
                                    Refl -> Refl

runtimeAltRsWeakenRight ::
    foreach (sigEnv :: SigEnv) (sc1 :: NameScope) (sc2 :: NameScope) (cnames :: List Name) (cs :: List Con) (salts :: List SAltR) (xs :: List RuntimeAlt) ->
    runtimeAltRs sigEnv sc1 cnames cs salts :~: Just xs ->
    runtimeAltRs sigEnv (appendNameScope sc1 sc2) cnames cs salts :~: Just xs
runtimeAltRsWeakenRight _ _ _ _ _ [] _ eq = eq
runtimeAltRsWeakenRight sigEnv sc1 sc2 cnames cs (SAltR cname binders eqNm body : rest) _ eq =
    case findConSpec cname Zero cnames cs of
        Nothing -> case eq of {}
        Just (MkConSpec _ slots) -> case extractVanillaFields slots of
            Nothing -> case eq of {}
            Just fts -> case extendAltRNameScope fts sc1 binders eqNm of
                Nothing -> case eq of {}
                Just bodySc -> case runtimeResolve sigEnv bodySc body of
                    Nothing -> case eq of {}
                    Just bodyR -> case runtimeAltRs sigEnv sc1 cnames cs rest of
                        Nothing -> case eq of {}
                        Just more -> case eq of
                            Refl -> case extendAltRAppend fts sc1 sc2 binders eqNm bodySc Refl of
                                Refl -> case runtimeResolveWeakenRight sigEnv bodySc sc2 body bodyR Refl of
                                    Refl -> case runtimeAltRsWeakenRight sigEnv sc1 sc2 cnames cs rest more Refl of
                                        Refl -> Refl

runtimeExprsWeakenRight ::
    foreach (sigEnv :: SigEnv) (sc1 :: NameScope) (sc2 :: NameScope) (ses :: List SExpr) (rs :: List RTerm) ->
    runtimeExprs sigEnv sc1 ses :~: Just rs ->
    runtimeExprs sigEnv (appendNameScope sc1 sc2) ses :~: Just rs
runtimeExprsWeakenRight _ _ _ [] _ eq = eq
runtimeExprsWeakenRight sigEnv sc1 sc2 (se : rest) _ eq = case runtimeResolve sigEnv sc1 se of
    Nothing -> case eq of {}
    Just r -> case runtimeExprs sigEnv sc1 rest of
        Nothing -> case eq of {}
        Just rs -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se r Refl of
                Refl -> case runtimeExprsWeakenRight sigEnv sc1 sc2 rest rs Refl of Refl -> Refl

runtimeLitAltsWeakenRight ::
    foreach (sigEnv :: SigEnv) (sc1 :: NameScope) (sc2 :: NameScope) (slalts :: List SLitAlt) (rs :: List RTerm) ->
    runtimeLitAlts sigEnv sc1 slalts :~: Just rs ->
    runtimeLitAlts sigEnv (appendNameScope sc1 sc2) slalts :~: Just rs
runtimeLitAltsWeakenRight _ _ _ [] _ eq = eq
runtimeLitAltsWeakenRight sigEnv sc1 sc2 (SLitAlt _ nm sbody : rest) _ eq =
    case runtimeResolve sigEnv (Just nm : sc1) sbody of
        Nothing -> case eq of {}
        Just r -> case runtimeLitAlts sigEnv sc1 rest of
            Nothing -> case eq of {}
            Just rs -> case eq of
                Refl -> case runtimeResolveWeakenRight sigEnv (Just nm : sc1) sc2 sbody r Refl of
                    Refl -> case runtimeLitAltsWeakenRight sigEnv sc1 sc2 rest rs Refl of Refl -> Refl

runtimeResolveWeakenRight ::
    foreach (sigEnv :: SigEnv) (sc1 :: NameScope) (sc2 :: NameScope) (se :: SExpr) (r :: RTerm) ->
    runtimeResolve sigEnv sc1 se :~: Just r ->
    runtimeResolve sigEnv (appendNameScope sc1 sc2) se :~: Just r
runtimeResolveWeakenRight _ sc1 sc2 (SEVar nm) _ eq = case lookupNameIdx nm sc1 of
    Nothing -> case eq of {}
    Just k -> case eq of Refl -> case lookupWeakenRight nm Zero sc1 sc2 k Refl of Refl -> Refl
runtimeResolveWeakenRight _ _ _ (SEMatch _) _ eq = eq
runtimeResolveWeakenRight _ _ _ SEMultOne _ eq = eq
runtimeResolveWeakenRight _ _ _ SEMultMany _ eq = eq
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEMultMul se1 se2) _ eq = case runtimeResolve sigEnv sc1 se1 of
    Nothing -> case eq of {}
    Just r1 -> case runtimeResolve sigEnv sc1 se2 of
        Nothing -> case eq of {}
        Just r2 -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se1 r1 Refl of
                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se2 r2 Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SELam _ nm _ sb) _ eq = case runtimeResolve sigEnv (Just nm : sc1) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv (Just nm : sc1) sc2 sb b Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SELamR _ _ nm _ sb) _ eq = case runtimeResolve sigEnv (Just nm : sc1) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv (Just nm : sc1) sc2 sb b Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEIntAdd _ sf sa) _ eq = case runtimeResolve sigEnv sc1 sf of
    Nothing -> case eq of {}
    Just f -> case runtimeResolve sigEnv sc1 sa of
        Nothing -> case eq of {}
        Just a -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sf f Refl of
                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sa a Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SESolo sf) _ eq = case runtimeResolve sigEnv sc1 sf of
    Nothing -> case eq of {}
    Just field -> case eq of
        Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sf field Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECaseSolo sf sa) _ eq = case runtimeResolve sigEnv sc1 sf of
    Nothing -> case eq of {}
    Just f -> case runtimeResolve sigEnv sc1 sa of
        Nothing -> case eq of {}
        Just a -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sf f Refl of
                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sa a Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEApp sf sa) _ eq = case runtimeResolve sigEnv sc1 sf of
    Nothing -> case eq of {}
    Just f -> case runtimeResolve sigEnv sc1 sa of
        Nothing -> case eq of {}
        Just a -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sf f Refl of
                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sa a Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SETLam nm _ sb) _ eq = case runtimeResolve sigEnv (Just nm : sc1) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv (Just nm : sc1) sc2 sb b Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SETApp se _) _ eq = case runtimeResolve sigEnv sc1 se of
    Nothing -> case eq of {}
    Just e -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se e Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECoLam mnm _ _ sb) _ eq = case runtimeResolve sigEnv (mnm : sc1) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv (mnm : sc1) sc2 sb b Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECoLamR mnm _ _ sb) _ eq = case runtimeResolve sigEnv (mnm : sc1) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv (mnm : sc1) sc2 sb b Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECoApp se _) _ eq = case runtimeResolve sigEnv sc1 se of
    Nothing -> case eq of {}
    Just e -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se e Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECoAppR se _) _ eq = case runtimeResolve sigEnv sc1 se of
    Nothing -> case eq of {}
    Just e -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se e Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECast se _) r eq = runtimeResolveWeakenRight sigEnv sc1 sc2 se r eq
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECastR se _) r eq = runtimeResolveWeakenRight sigEnv sc1 sc2 se r eq
runtimeResolveWeakenRight sigEnv sc1 sc2 (SESubMult se _) r eq = runtimeResolveWeakenRight sigEnv sc1 sc2 se r eq
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECon cname _ sargs) _ eq =
    case inspect (lookupConMeta cname) (rawCons (sigEnvRaw sigEnv)) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just (MkConMeta _ _ _ True _)) Refl -> case eq of {}
        Reveal (Just (MkConMeta _ _ _ False tags)) Refl -> case inspect (runtimeConArgs sigEnv sc1 tags) sargs of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just es) Refl -> case eq of
                Refl -> case runtimeConArgsWeakenRight sigEnv sc1 sc2 tags sargs es Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SENewWrap _ _ se) r eq = runtimeResolveWeakenRight sigEnv sc1 sc2 se r eq
runtimeResolveWeakenRight sigEnv sc1 sc2 (SENewUnwrap _ _ se) r eq = runtimeResolveWeakenRight sigEnv sc1 sc2 se r eq
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECase _ sscrut sscrutTy _ salts) _ eq =
    case inspect (runtimeResolve sigEnv sc1) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAlts sigEnv sc1 cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (orderRuntimeAlts cnames) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just _) Refl -> case eq of
                                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sscrut scrut Refl of
                                    Refl -> case runtimeAltsWeakenRight sigEnv sc1 sc2 cnames cs salts resolved Refl of
                                        Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECaseR _ sscrut sscrutTy _ salts) _ eq =
    case inspect (runtimeResolve sigEnv sc1) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAltRs sigEnv sc1 cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (orderRuntimeAlts cnames) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just _) Refl -> case eq of
                                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sscrut scrut Refl of
                                    Refl -> case runtimeAltRsWeakenRight sigEnv sc1 sc2 cnames cs salts resolved Refl of
                                        Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECaseRaw _ _ sscrut _ salts) _ eq = case runtimeResolve sigEnv sc1 sscrut of
    Nothing -> case eq of {}
    Just scrut -> case runtimeExprs sigEnv sc1 salts of
        Nothing -> case eq of {}
        Just alts -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sscrut scrut Refl of
                Refl -> case runtimeExprsWeakenRight sigEnv sc1 sc2 salts alts Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECaseRRaw _ _ _ sscrut _ _ salts) _ eq = case runtimeResolve sigEnv sc1 sscrut of
    Nothing -> case eq of {}
    Just scrut -> case runtimeExprs sigEnv sc1 salts of
        Nothing -> case eq of {}
        Just alts -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sscrut scrut Refl of
                Refl -> case runtimeExprsWeakenRight sigEnv sc1 sc2 salts alts Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECaseMatch sscrut _ sm su) _ eq = case runtimeResolve sigEnv sc1 sscrut of
    Nothing -> case eq of {}
    Just scrut -> case runtimeResolve sigEnv sc1 sm of
        Nothing -> case eq of {}
        Just m -> case runtimeResolve sigEnv sc1 su of
            Nothing -> case eq of {}
            Just u -> case eq of
                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sscrut scrut Refl of
                    Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sm m Refl of
                        Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 su u Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SECaseLit sscrut _ slalts defNm sdef) _ eq = case runtimeResolve sigEnv sc1 sscrut of
    Nothing -> case eq of {}
    Just scrut -> case runtimeLitAlts sigEnv sc1 slalts of
        Nothing -> case eq of {}
        Just arms -> case runtimeResolve sigEnv (Just defNm : sc1) sdef of
            Nothing -> case eq of {}
            Just def -> case eq of
                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sscrut scrut Refl of
                    Refl -> case runtimeLitAltsWeakenRight sigEnv sc1 sc2 slalts arms Refl of
                        Refl -> case runtimeResolveWeakenRight sigEnv (Just defNm : sc1) sc2 sdef def Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SELet _ nm _ se1 se2) _ eq = case runtimeResolve sigEnv sc1 se1 of
    Nothing -> case eq of {}
    Just e1 -> case runtimeResolve sigEnv (Just nm : sc1) se2 of
        Nothing -> case eq of {}
        Just e2 -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 se1 e1 Refl of
                Refl -> case runtimeResolveWeakenRight sigEnv (Just nm : sc1) sc2 se2 e2 Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEFix nm _ sb) _ eq = case runtimeResolve sigEnv (Just nm : sc1) sb of
    Nothing -> case eq of {}
    Just b -> case eq of Refl -> case runtimeResolveWeakenRight sigEnv (Just nm : sc1) sc2 sb b Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEPack _ _ se) r eq = runtimeResolveWeakenRight sigEnv sc1 sc2 se r eq
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEUnpack _ wnm xnm _ sp _ sbody) _ eq = case runtimeResolve sigEnv sc1 sp of
    Nothing -> case eq of {}
    Just p -> case runtimeResolve sigEnv (Just xnm : Just wnm : sc1) sbody of
        Nothing -> case eq of {}
        Just body -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sp p Refl of
                Refl -> case runtimeResolveWeakenRight sigEnv (Just xnm : Just wnm : sc1) sc2 sbody body Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEUnpackPack _ wnm xnm _ _ spayload sbody) _ eq = case runtimeResolve sigEnv sc1 spayload of
    Nothing -> case eq of {}
    Just p -> case runtimeResolve sigEnv (Just xnm : Just wnm : sc1) sbody of
        Nothing -> case eq of {}
        Just body -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 spayload p Refl of
                Refl -> case runtimeResolveWeakenRight sigEnv (Just xnm : Just wnm : sc1) sc2 sbody body Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEUnpackCase wnm _ spkg _ sarms) _ eq = case runtimeResolve sigEnv sc1 spkg of
    Nothing -> case eq of {}
    Just p -> case runtimeExprs sigEnv (Just wnm : sc1) sarms of
        Nothing -> case eq of {}
        Just arms -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 spkg p Refl of
                Refl -> case runtimeExprsWeakenRight sigEnv (Just wnm : sc1) sc2 sarms arms Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEUnpackNested w1 w2 _ spkg _ sarms) _ eq = case runtimeResolve sigEnv sc1 spkg of
    Nothing -> case eq of {}
    Just p -> case runtimeExprs sigEnv (Just w2 : Just w1 : sc1) sarms of
        Nothing -> case eq of {}
        Just arms -> case eq of
            Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 spkg p Refl of
                Refl -> case runtimeExprsWeakenRight sigEnv (Just w2 : Just w1 : sc1) sc2 sarms arms Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEPrivateField _ _ scur) r eq = runtimeResolveWeakenRight sigEnv sc1 sc2 scur r eq
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEObservedCase wnm onm _ sorig scur _ sarms) _ eq = case runtimeResolve sigEnv sc1 sorig of
    Nothing -> case eq of {}
    Just orig -> case runtimeResolve sigEnv sc1 scur of
        Nothing -> case eq of {}
        Just cur -> case runtimeExprs sigEnv (Just onm : Just wnm : sc1) sarms of
            Nothing -> case eq of {}
            Just arms -> case eq of
                Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 sorig orig Refl of
                    Refl -> case runtimeResolveWeakenRight sigEnv sc1 sc2 scur cur Refl of
                        Refl -> case runtimeExprsWeakenRight sigEnv (Just onm : Just wnm : sc1) sc2 sarms arms Refl of Refl -> Refl
runtimeResolveWeakenRight sigEnv sc1 sc2 (SEObservedField _ scur _) r eq = runtimeResolveWeakenRight sigEnv sc1 sc2 scur r eq
runtimeResolveWeakenRight _ _ _ (SEAbsurd _ _) _ eq = eq
runtimeResolveWeakenRight _ _ _ (SELit _) _ eq = eq

--------------------------------------------------------------------------------
-- Direct named substitution on SExpr
--------------------------------------------------------------------------------

-- | Canonical erased surface expression resolving to 'RAbsurd' in any scope.
erasedSurface :: SExpr
erasedSurface = SEAbsurd STMatchability (SCoRefl STMatchability)

orBoolS :: Bool -> Bool -> Bool
orBoolS True _ = True
orBoolS False b = b

shadowedMaybe :: Name -> Maybe Name -> Bool
shadowedMaybe _ Nothing = False
shadowedMaybe x (Just y) = sameName x y

ifSExpr :: Bool -> SExpr -> SExpr -> SExpr
ifSExpr True t _ = t
ifSExpr False _ f = f

ifSExprs :: Bool -> List SExpr -> List SExpr -> List SExpr
ifSExprs True t _ = t
ifSExprs False _ f = f

substSConArg :: Name -> SExpr -> SConArg -> SConArg
substSConArg _ _ (SArgTy t) = SArgTy t
substSConArg _ _ (SArgCo c) = SArgCo c
substSConArg _ _ (SArgRCo r) = SArgRCo r
substSConArg x arg (SArgTm e) = SArgTm (substSExpr x arg e)

substSConArgs :: Name -> SExpr -> List SConArg -> List SConArg
substSConArgs _ _ [] = []
substSConArgs x arg (a : as) = substSConArg x arg a : substSConArgs x arg as

substSAlts :: Name -> SExpr -> List SAlt -> List SAlt
substSAlts _ _ [] = []
substSAlts x arg (SAlt cname bs body : rest) =
    SAlt cname bs (ifSExpr (memName x bs) body (substSExpr x arg body)) : substSAlts x arg rest

substSAltRs :: Name -> SExpr -> List SAltR -> List SAltR
substSAltRs _ _ [] = []
substSAltRs x arg (SAltR cname bs eqNm body : rest) =
    SAltR cname bs eqNm (ifSExpr (orBoolS (memName x bs) (sameName x eqNm)) body (substSExpr x arg body)) : substSAltRs x arg rest

substSExprs :: Name -> SExpr -> List SExpr -> List SExpr
substSExprs _ _ [] = []
substSExprs x arg (e : es) = substSExpr x arg e : substSExprs x arg es

substSLitAlts :: Name -> SExpr -> List SLitAlt -> List SLitAlt
substSLitAlts _ _ [] = []
substSLitAlts x arg (SLitAlt lit nm body : rest) =
    SLitAlt lit nm (ifSExpr (sameName x nm) body (substSExpr x arg body)) : substSLitAlts x arg rest

-- | Capture-avoiding substitution of a closed surface expression @arg@ for @x@.
substSExpr :: Name -> SExpr -> SExpr -> SExpr
substSExpr x arg (SEVar nm) = ifSExpr (sameName x nm) arg (SEVar nm)
substSExpr _ _ (SEMatch mf) = SEMatch mf
substSExpr _ _ SEMultOne = SEMultOne
substSExpr _ _ SEMultMany = SEMultMany
substSExpr x arg (SEMultMul e1 e2) = SEMultMul (substSExpr x arg e1) (substSExpr x arg e2)
substSExpr x arg (SELam mp nm a b) = SELam mp nm a (ifSExpr (sameName x nm) b (substSExpr x arg b))
substSExpr x arg (SELamR vis mp nm a b) = SELamR vis mp nm a (ifSExpr (sameName x nm) b (substSExpr x arg b))
substSExpr x arg (SESolo field) = SESolo (substSExpr x arg field)
substSExpr x arg (SECaseSolo producer arm) = SECaseSolo (substSExpr x arg producer) (substSExpr x arg arm)
substSExpr x arg (SEIntAdd w left right) = SEIntAdd w (substSExpr x arg left) (substSExpr x arg right)
substSExpr x arg (SEApp f e) = SEApp (substSExpr x arg f) (substSExpr x arg e)
substSExpr x arg (SETLam nm k b) = SETLam nm k (ifSExpr (sameName x nm) b (substSExpr x arg b))
substSExpr x arg (SETApp e t) = SETApp (substSExpr x arg e) t
substSExpr x arg (SECoLam mnm l r b) = SECoLam mnm l r (ifSExpr (shadowedMaybe x mnm) b (substSExpr x arg b))
substSExpr x arg (SECoLamR mnm l r b) = SECoLamR mnm l r (ifSExpr (shadowedMaybe x mnm) b (substSExpr x arg b))
substSExpr x arg (SECoApp e c) = SECoApp (substSExpr x arg e) c
substSExpr x arg (SECoAppR e r) = SECoAppR (substSExpr x arg e) r
substSExpr x arg (SECast e c) = SECast (substSExpr x arg e) c
substSExpr x arg (SECastR e r) = SECastR (substSExpr x arg e) r
substSExpr x arg (SESubMult e sc) = SESubMult (substSExpr x arg e) sc
substSExpr x arg (SECon cname ts args) = SECon cname ts (substSConArgs x arg args)
substSExpr x arg (SENewWrap nm ts e) = SENewWrap nm ts (substSExpr x arg e)
substSExpr x arg (SENewUnwrap nm ts e) = SENewUnwrap nm ts (substSExpr x arg e)
substSExpr x arg (SECase q scrut st rt alts) =
    SECase q (substSExpr x arg scrut) st rt (substSAlts x arg alts)
substSExpr x arg (SECaseR q scrut st rt alts) =
    SECaseR q (substSExpr x arg scrut) st rt (substSAltRs x arg alts)
substSExpr x arg (SECaseRaw mHint q scrut rt alts) =
    SECaseRaw mHint q (substSExpr x arg scrut) rt (substSExprs x arg alts)
substSExpr x arg (SECaseRRaw mHint q idx scrut co rt alts) =
    SECaseRRaw mHint q idx (substSExpr x arg scrut) co rt (substSExprs x arg alts)
substSExpr x arg (SECaseMatch scrut rt m u) =
    SECaseMatch (substSExpr x arg scrut) rt (substSExpr x arg m) (substSExpr x arg u)
substSExpr x arg (SECaseLit scrut rt lalts defNm defBody) =
    SECaseLit
        (substSExpr x arg scrut)
        rt
        (substSLitAlts x arg lalts)
        defNm
        (ifSExpr (sameName x defNm) defBody (substSExpr x arg defBody))
substSExpr x arg (SELet mp nm a e1 e2) =
    SELet mp nm a (substSExpr x arg e1) (ifSExpr (sameName x nm) e2 (substSExpr x arg e2))
substSExpr x arg (SEFix nm a b) = SEFix nm a (ifSExpr (sameName x nm) b (substSExpr x arg b))
substSExpr x arg (SEPack s w e) = SEPack s w (substSExpr x arg e)
substSExpr x arg (SEUnpack q wnm xnm s p r body) =
    SEUnpack q wnm xnm s (substSExpr x arg p) r (ifSExpr (orBoolS (sameName x wnm) (sameName x xnm)) body (substSExpr x arg body))
substSExpr x arg (SEUnpackPack q wnm xnm s w p body) =
    SEUnpackPack q wnm xnm s w (substSExpr x arg p) (ifSExpr (orBoolS (sameName x wnm) (sameName x xnm)) body (substSExpr x arg body))
substSExpr x arg (SEUnpackCase wnm s p r arms) =
    SEUnpackCase wnm s (substSExpr x arg p) r (ifSExprs (sameName x wnm) arms (substSExprs x arg arms))
substSExpr x arg (SEUnpackNested w1 w2 s p r arms) =
    SEUnpackNested w1 w2 s (substSExpr x arg p) r (ifSExprs (orBoolS (sameName x w1) (sameName x w2)) arms (substSExprs x arg arms))
substSExpr x arg (SEPrivateField s orig cur) =
    SEPrivateField s (substSExpr x arg orig) (substSExpr x arg cur)
substSExpr x arg (SEObservedCase wnm onm s orig cur r arms) =
    SEObservedCase
        wnm
        onm
        s
        (substSExpr x arg orig)
        (substSExpr x arg cur)
        r
        (ifSExprs (orBoolS (sameName x wnm) (sameName x onm)) arms (substSExprs x arg arms))
substSExpr x arg (SEObservedField s cur term) =
    SEObservedField s (substSExpr x arg cur) (substSExpr x arg term)
substSExpr _ _ (SEAbsurd r c) = SEAbsurd r c
substSExpr _ _ (SELit l) = SELit l

-- | Substitute for an optional binder name (no-op on anonymous 'Nothing').
substMaybeSExpr :: Maybe Name -> SExpr -> SExpr -> SExpr
substMaybeSExpr Nothing _ b = b
substMaybeSExpr (Just x) arg b = substSExpr x arg b

-- | Substitute @x := arg@ into @body@ unless @x@ is shadowed by one of @inner@.
substUnder :: List Name -> Name -> SExpr -> SExpr -> SExpr
substUnder inner x arg body = ifSExpr (memName x inner) body (substSExpr x arg body)

appendNames :: List Name -> List Name -> List Name
appendNames [] ys = ys
appendNames (x : xs) ys = x : appendNames xs ys

{- | Substitute constructor pattern binders with telescope-ordered arguments,
respecting additional inner binders @extra@ (such as the refinement equality binder of 'SECaseR').
-}
substConArgsUnder :: List Name -> List Name -> List SConArg -> SExpr -> SExpr
substConArgsUnder _ [] [] body = body
substConArgsUnder extra (b : bs) (SArgTy _ : args) body =
    substConArgsUnder extra bs args (substUnder (appendNames extra bs) b (SEAbsurd STMatchability (SCoRefl STMatchability)) body)
substConArgsUnder extra (b : bs) (SArgCo _ : args) body =
    substConArgsUnder extra bs args (substUnder (appendNames extra bs) b (SEAbsurd STMatchability (SCoRefl STMatchability)) body)
substConArgsUnder extra (b : bs) (SArgRCo _ : args) body =
    substConArgsUnder extra bs args (substUnder (appendNames extra bs) b (SEAbsurd STMatchability (SCoRefl STMatchability)) body)
substConArgsUnder extra (b : bs) (SArgTm arg : args) body =
    substConArgsUnder extra bs args (substUnder (appendNames extra bs) b arg body)
substConArgsUnder _ _ _ body = body

-- | Substitute constructor pattern binders with telescope-ordered arguments.
substConArgs :: List Name -> List SConArg -> SExpr -> SExpr
substConArgs bs args body = substConArgsUnder [] bs args body

-- | Wrap a top-level definition telescope around an entry expression as nested @let@ bindings.
wrapSurfaceDefs :: List SDef -> SExpr -> SExpr
wrapSurfaceDefs [] entry = entry
wrapSurfaceDefs (SDefOpaque nm ty body : rest) entry =
    SELet STMultMany nm ty body (wrapSurfaceDefs rest entry)
wrapSurfaceDefs (SDefTransparent nm eqNm ty body : rest) entry =
    SELet STMultMany nm ty body (SECoApp (SECoLam (Just eqNm) ty ty (wrapSurfaceDefs rest entry)) (SCoRefl ty))
wrapSurfaceDefs (SDefAssumed _ _ : rest) entry = wrapSurfaceDefs rest entry

-- | Wrap a surface program's definition telescope around its entry expression.
wrapSurfaceProgram :: SProgram -> SExpr
wrapSurfaceProgram (SProgram _ defs entry) = wrapSurfaceDefs defs entry

--------------------------------------------------------------------------------
-- Proof 2: runtimeResolveShadowSubst and runtimeResolveSubst
--------------------------------------------------------------------------------

-- | Evidence that removing @mx@ after @prefix@ never exposes a hit at @mx@.
type ShadowedAt :: Maybe Name -> NameScope -> Type
data ShadowedAt mx prefix where
    ShadowAnon :: ShadowedAt Nothing prefix
    ShadowBound :: memNameScope x prefix :~: True -> ShadowedAt (Just x) prefix

shadowStep ::
    foreach (mx :: Maybe Name) (m :: Maybe Name) (prefix :: NameScope) ->
    ShadowedAt mx prefix ->
    ShadowedAt mx (m : prefix)
shadowStep Nothing _ _ ShadowAnon = ShadowAnon
shadowStep (Just x) m p (ShadowBound eq) = ShadowBound (memStep x m p eq)
  where
    memStep :: foreach (a :: Name) (hd :: Maybe Name) (rest :: NameScope) -> memNameScope a rest :~: True -> memNameScope a (hd : rest) :~: True
    memStep _ Nothing _ e = e
    memStep a (Just y) _ e = case sameName a y of
        True -> Refl
        False -> e

data ShiftedIdx nm idx sc k where
    MkShiftedIdx :: foreach (k' :: Nat) -> lookupNameIdxAcc nm idx sc :~: Just k' -> k :~: Succ k' -> ShiftedIdx nm idx sc k

lookupShiftIdx ::
    foreach (nm :: Name) (idx :: Nat) (sc :: NameScope) (k :: Nat) ->
    lookupNameIdxAcc nm (Succ idx) sc :~: Just k ->
    ShiftedIdx nm idx sc k
lookupShiftIdx _ _ [] _ eq = case eq of {}
lookupShiftIdx nm idx (Nothing : rest) k eq = case lookupShiftIdx nm (Succ idx) rest k eq of
    MkShiftedIdx k' eqL eqK -> MkShiftedIdx k' eqL eqK
lookupShiftIdx nm idx (Just y : rest) k eq = case sameName nm y of
    True -> case eq of Refl -> MkShiftedIdx idx Refl Refl
    False -> case lookupShiftIdx nm (Succ idx) rest k eq of
        MkShiftedIdx k' eqL eqK -> MkShiftedIdx k' eqL eqK

lookupGeIdx ::
    foreach (nm :: Name) (idx :: Nat) (sc :: NameScope) (k :: Nat) ->
    lookupNameIdxAcc nm idx sc :~: Just k ->
    LE idx k
lookupGeIdx _ _ [] _ eq = case eq of {}
lookupGeIdx nm idx (Nothing : rest) k eq = lePredL (lookupGeIdx nm (Succ idx) rest k eq)
lookupGeIdx nm idx (Just y : rest) k eq = case sameName nm y of
    True -> case eq of Refl -> leReflS idx
    False -> lePredL (lookupGeIdx nm (Succ idx) rest k eq)

leReflS :: foreach (n :: Nat) -> LE n n
leReflS Zero = LEZero
leReflS (Succ n) = LESucc (leReflS n)

lePredL :: LE (Succ a) b -> LE a b
lePredL (LESucc le) = leTransS le

data DropLookupRes c argR k m where
    MkDropLookupRes :: foreach (k' :: Nat) -> m :~: Just k' -> substRTerm c argR (RVar k) :~: RVar k' -> DropLookupRes c argR k m

dropLookupAnon ::
    foreach (nm :: Name) (idx :: Nat) (prefix :: NameScope) (suffix :: NameScope) (k :: Nat) (argR :: RTerm) ->
    lookupNameIdxAcc nm idx (appendNameScope prefix (Nothing : suffix)) :~: Just k ->
    DropLookupRes (addNatS idx (lenNameScope prefix)) argR k (lookupNameIdxAcc nm idx (appendNameScope prefix suffix))
dropLookupAnon nm idx [] suffix k _ eq = case addNatZeroR idx of
    Refl -> case lookupShiftIdx nm idx suffix k eq of
        MkShiftedIdx k' eqL eqK -> case eqK of
            Refl -> case thickGe idx k' (lookupGeIdx nm idx suffix k' eqL) of
                Refl -> MkDropLookupRes k' eqL Refl
dropLookupAnon nm idx (Nothing : rest) suffix k argR eq =
    case addNatSuccR idx (lenNameScope rest) of
        Refl -> dropLookupAnon nm (Succ idx) rest suffix k argR eq
dropLookupAnon nm idx (Just y : rest) suffix k argR eq = case sameName nm y of
    True -> case eq of
        Refl -> case addNatSuccR idx (lenNameScope rest) of
            Refl -> case thickLt (Succ (addNatS idx (lenNameScope rest))) idx (LESucc (leAddR idx (lenNameScope rest))) of
                Refl -> MkDropLookupRes idx Refl Refl
    False -> case addNatSuccR idx (lenNameScope rest) of
        Refl -> dropLookupAnon nm (Succ idx) rest suffix k argR eq

dropLookupBound ::
    foreach (nm :: Name) (idx :: Nat) (prefix :: NameScope) (x :: Name) (suffix :: NameScope) (k :: Nat) (argR :: RTerm) ->
    memNameScope x prefix :~: True ->
    lookupNameIdxAcc nm idx (appendNameScope prefix (Just x : suffix)) :~: Just k ->
    DropLookupRes (addNatS idx (lenNameScope prefix)) argR k (lookupNameIdxAcc nm idx (appendNameScope prefix suffix))
dropLookupBound _ _ [] _ _ _ _ eqMem _ = case eqMem of {}
dropLookupBound nm idx (Nothing : rest) x suffix k argR eqMem eq =
    case addNatSuccR idx (lenNameScope rest) of
        Refl -> dropLookupBound nm (Succ idx) rest x suffix k argR eqMem eq
dropLookupBound nm idx (Just y : rest) x suffix k argR eqMem eq = case sameName nm y of
    True -> case eq of
        Refl -> case addNatSuccR idx (lenNameScope rest) of
            Refl -> case thickLt (Succ (addNatS idx (lenNameScope rest))) idx (LESucc (leAddR idx (lenNameScope rest))) of
                Refl -> MkDropLookupRes idx Refl Refl
    False -> case addNatSuccR idx (lenNameScope rest) of
        Refl -> case sameName x y of
            True -> case sameNameTrue x y Refl of
                Refl -> dropLookupNeq nm (Succ idx) rest x suffix k argR Refl eq
            False -> dropLookupBound nm (Succ idx) rest x suffix k argR eqMem eq

dropLookupNeq ::
    foreach (nm :: Name) (idx :: Nat) (prefix :: NameScope) (x :: Name) (suffix :: NameScope) (k :: Nat) (argR :: RTerm) ->
    sameName nm x :~: False ->
    lookupNameIdxAcc nm idx (appendNameScope prefix (Just x : suffix)) :~: Just k ->
    DropLookupRes (addNatS idx (lenNameScope prefix)) argR k (lookupNameIdxAcc nm idx (appendNameScope prefix suffix))
dropLookupNeq nm idx [] x suffix k _ neq eq = case addNatZeroR idx of
    Refl -> case sameName nm x of
        True -> case neq of {}
        False -> case lookupShiftIdx nm idx suffix k eq of
            MkShiftedIdx k' eqL eqK -> case eqK of
                Refl -> case thickGe idx k' (lookupGeIdx nm idx suffix k' eqL) of
                    Refl -> MkDropLookupRes k' eqL Refl
dropLookupNeq nm idx (Nothing : rest) x suffix k argR neq eq =
    case addNatSuccR idx (lenNameScope rest) of
        Refl -> dropLookupNeq nm (Succ idx) rest x suffix k argR neq eq
dropLookupNeq nm idx (Just y : rest) x suffix k argR neq eq = case sameName nm y of
    True -> case eq of
        Refl -> case addNatSuccR idx (lenNameScope rest) of
            Refl -> case thickLt (Succ (addNatS idx (lenNameScope rest))) idx (LESucc (leAddR idx (lenNameScope rest))) of
                Refl -> MkDropLookupRes idx Refl Refl
    False -> case addNatSuccR idx (lenNameScope rest) of
        Refl -> dropLookupNeq nm (Succ idx) rest x suffix k argR neq eq

dropLookupHit ::
    foreach (x :: Name) (idx :: Nat) (prefix :: NameScope) (suffix :: NameScope) (k :: Nat) ->
    memNameScope x prefix :~: False ->
    lookupNameIdxAcc x idx (appendNameScope prefix (Just x : suffix)) :~: Just k ->
    k :~: addNatS idx (lenNameScope prefix)
dropLookupHit x idx [] _ _ _ eq = case addNatZeroR idx of
    Refl -> case sameNameRefl x of
        Refl -> case eq of Refl -> Refl
dropLookupHit x idx (Nothing : rest) suffix k eqMem eq =
    case addNatSuccR idx (lenNameScope rest) of
        Refl -> dropLookupHit x (Succ idx) rest suffix k eqMem eq
dropLookupHit x idx (Just y : rest) suffix k eqMem eq = case sameName x y of
    True -> case eqMem of {}
    False -> case addNatSuccR idx (lenNameScope rest) of
        Refl -> dropLookupHit x (Succ idx) rest suffix k eqMem eq

dropLookupShadow ::
    foreach (nm :: Name) (prefix :: NameScope) (mx :: Maybe Name) (suffix :: NameScope) (k :: Nat) (argR :: RTerm) ->
    ShadowedAt mx prefix ->
    lookupNameIdx nm (appendNameScope prefix (mx : suffix)) :~: Just k ->
    DropLookupRes (lenNameScope prefix) argR k (lookupNameIdx nm (appendNameScope prefix suffix))
dropLookupShadow nm prefix Nothing suffix k argR ShadowAnon eq = dropLookupAnon nm Zero prefix suffix k argR eq
dropLookupShadow nm prefix (Just x) suffix k argR (ShadowBound eqMem) eq = dropLookupBound nm Zero prefix x suffix k argR eqMem eq

-- | Substitution commutes with 'wrapRuntimeAltBody' when @argR@ is closed.
substWrapAltBody ::
    foreach (slots :: List Slot) (c :: Nat) (argR :: RTerm) (bodyR :: RTerm) ->
    ClosedRAt Zero argR ->
    substRTerm c argR (wrapRuntimeAltBody slots bodyR)
        :~: wrapRuntimeAltBody slots (substRTerm (addNatS (lenSlots slots) c) argR bodyR)
substWrapAltBody [] _ _ _ _ = Refl
substWrapAltBody (SEx _ : slots) c argR bodyR closedArg =
    case closedRShift Zero argR closedArg of
        Refl -> case addNatSuccR (lenSlots slots) c of
            Refl -> case substWrapAltBody slots (Succ c) argR bodyR closedArg of Refl -> Refl
substWrapAltBody (SEq _ : slots) c argR bodyR closedArg =
    case closedRShift Zero argR closedArg of
        Refl -> case addNatSuccR (lenSlots slots) c of
            Refl -> case substWrapAltBody slots (Succ c) argR bodyR closedArg of Refl -> Refl
substWrapAltBody (SEqR _ : slots) c argR bodyR closedArg =
    case closedRShift Zero argR closedArg of
        Refl -> case addNatSuccR (lenSlots slots) c of
            Refl -> case substWrapAltBody slots (Succ c) argR bodyR closedArg of Refl -> Refl
substWrapAltBody (SSizeOrd _ _ _ _ : slots) c argR bodyR closedArg =
    case closedRShift Zero argR closedArg of
        Refl -> case addNatSuccR (lenSlots slots) c of
            Refl -> case substWrapAltBody slots (Succ c) argR bodyR closedArg of Refl -> Refl
substWrapAltBody (SPrimField _ : slots) c argR bodyR closedArg =
    case closedRShift Zero argR closedArg of
        Refl -> case addNatSuccR (lenSlots slots) c of
            Refl -> case substWrapAltBody slots (Succ c) argR bodyR closedArg of Refl -> Refl
substWrapAltBody (SField _ _ : slots) c argR bodyR closedArg =
    case closedRShift Zero argR closedArg of
        Refl -> case addNatSuccR (lenSlots slots) c of
            Refl -> case substWrapAltBody slots (Succ c) argR bodyR closedArg of Refl -> Refl

lenSlots :: List Slot -> Nat
lenSlots [] = Zero
lenSlots (_ : ss) = Succ (lenSlots ss)

lenVanillaFields :: List VanillaField -> Nat
lenVanillaFields [] = Zero
lenVanillaFields (_ : ts) = Succ (lenVanillaFields ts)

substWrapAltRBody ::
    foreach (fs :: List VanillaField) (c :: Nat) (argR :: RTerm) (bodyR :: RTerm) ->
    ClosedRAt Zero argR ->
    substRTerm c argR (wrapRuntimeAltRBody fs bodyR)
        :~: wrapRuntimeAltRBody fs (substRTerm (Succ (addNatS (lenVanillaFields fs) c)) argR bodyR)
substWrapAltRBody [] _ argR _ closedArg = case closedRShift Zero argR closedArg of Refl -> Refl
substWrapAltRBody (_ : fs) c argR bodyR closedArg =
    case closedRShift Zero argR closedArg of
        Refl -> case addNatSuccR (lenVanillaFields fs) c of
            Refl -> case substWrapAltRBody fs (Succ c) argR bodyR closedArg of Refl -> Refl

pushBinders :: List Name -> NameScope -> NameScope
pushBinders [] sc = sc
pushBinders (b : bs) sc = pushBinders bs (Just b : sc)

extendAltPush ::
    foreach (slots :: List Slot) (sc :: NameScope) (bs :: List Name) (bodySc :: NameScope) ->
    extendAltNameScope slots sc bs :~: Just bodySc ->
    bodySc :~: pushBinders bs sc
extendAltPush [] _ [] _ eq = case eq of Refl -> Refl
extendAltPush (_ : slots) sc (b : bs) bodySc eq = extendAltPush slots (Just b : sc) bs bodySc eq
extendAltPush [] _ (_ : _) _ eq = case eq of {}
extendAltPush (_ : _) _ [] _ eq = case eq of {}

extendAltLen ::
    foreach (slots :: List Slot) (sc :: NameScope) (bs :: List Name) (bodySc :: NameScope) ->
    extendAltNameScope slots sc bs :~: Just bodySc ->
    lenNameScope (pushBinders bs sc) :~: addNatS (lenSlots slots) (lenNameScope sc)
extendAltLen [] _ [] _ _ = Refl
extendAltLen (_ : slots) sc (b : bs) bodySc eq =
    case addNatSuccR (lenSlots slots) (lenNameScope sc) of
        Refl -> extendAltLen slots (Just b : sc) bs bodySc eq
extendAltLen [] _ (_ : _) _ eq = case eq of {}
extendAltLen (_ : _) _ [] _ eq = case eq of {}

extendAltTransfer ::
    foreach (slots :: List Slot) (sc1 :: NameScope) (sc2 :: NameScope) (bs :: List Name) (bodySc :: NameScope) ->
    extendAltNameScope slots sc1 bs :~: Just bodySc ->
    extendAltNameScope slots sc2 bs :~: Just (pushBinders bs sc2)
extendAltTransfer [] _ _ [] _ _ = Refl
extendAltTransfer (_ : slots) sc1 sc2 (b : bs) bodySc eq =
    extendAltTransfer slots (Just b : sc1) (Just b : sc2) bs bodySc eq
extendAltTransfer [] _ _ (_ : _) _ eq = case eq of {}
extendAltTransfer (_ : _) _ _ [] _ eq = case eq of {}

pushBindersAppend ::
    foreach (bs :: List Name) (p :: NameScope) (s :: NameScope) ->
    pushBinders bs (appendNameScope p s) :~: appendNameScope (pushBinders bs p) s
pushBindersAppend [] _ _ = Refl
pushBindersAppend (b : bs) p s = pushBindersAppend bs (Just b : p) s

memPushBinders ::
    foreach (x :: Name) (bs :: List Name) (p :: NameScope) ->
    memNameScope x (pushBinders bs p) :~: orBoolS (memName x bs) (memNameScope x p)
memPushBinders _ [] _ = Refl
memPushBinders x (b : bs) p =
    case memPushBinders x bs (Just b : p) of
        Refl -> case sameName x b of
            True -> case orBoolTrueR (memName x bs) of Refl -> Refl
            False -> Refl
  where
    orBoolTrueR :: foreach (u :: Bool) -> orBoolS u True :~: True
    orBoolTrueR True = Refl
    orBoolTrueR False = Refl

shadowPushBinders ::
    foreach (bs :: List Name) (mx :: Maybe Name) (p :: NameScope) ->
    ShadowedAt mx p ->
    ShadowedAt mx (pushBinders bs p)
shadowPushBinders [] _ _ sh = sh
shadowPushBinders (b : bs) mx p sh = shadowPushBinders bs mx (Just b : p) (shadowStep mx (Just b) p sh)

extendAltRPush ::
    foreach (fs :: List VanillaField) (sc :: NameScope) (bs :: List Name) (eqNm :: Name) (bodySc :: NameScope) ->
    extendAltRNameScope fs sc bs eqNm :~: Just bodySc ->
    bodySc :~: Just eqNm : pushBinders bs sc
extendAltRPush [] _ [] _ _ eq = case eq of Refl -> Refl
extendAltRPush (_ : fs) sc (b : bs) eqNm bodySc eq = extendAltRPush fs (Just b : sc) bs eqNm bodySc eq
extendAltRPush [] _ (_ : _) _ _ eq = case eq of {}
extendAltRPush (_ : _) _ [] _ _ eq = case eq of {}

extendAltRLen ::
    foreach (fs :: List VanillaField) (sc :: NameScope) (bs :: List Name) (eqNm :: Name) (bodySc :: NameScope) ->
    extendAltRNameScope fs sc bs eqNm :~: Just bodySc ->
    lenNameScope (pushBinders bs sc) :~: addNatS (lenVanillaFields fs) (lenNameScope sc)
extendAltRLen [] _ [] _ _ _ = Refl
extendAltRLen (_ : fs) sc (b : bs) eqNm bodySc eq =
    case addNatSuccR (lenVanillaFields fs) (lenNameScope sc) of
        Refl -> extendAltRLen fs (Just b : sc) bs eqNm bodySc eq
extendAltRLen [] _ (_ : _) _ _ eq = case eq of {}
extendAltRLen (_ : _) _ [] _ _ eq = case eq of {}

extendAltRTransfer ::
    foreach (fs :: List VanillaField) (sc1 :: NameScope) (sc2 :: NameScope) (bs :: List Name) (eqNm :: Name) (bodySc :: NameScope) ->
    extendAltRNameScope fs sc1 bs eqNm :~: Just bodySc ->
    extendAltRNameScope fs sc2 bs eqNm :~: Just (Just eqNm : pushBinders bs sc2)
extendAltRTransfer [] _ _ [] _ _ _ = Refl
extendAltRTransfer (_ : fs) sc1 sc2 (b : bs) eqNm bodySc eq =
    extendAltRTransfer fs (Just b : sc1) (Just b : sc2) bs eqNm bodySc eq
extendAltRTransfer [] _ _ (_ : _) _ _ eq = case eq of {}
extendAltRTransfer (_ : _) _ _ [] _ _ eq = case eq of {}

substRuntimeAlts :: Nat -> RTerm -> List RuntimeAlt -> List RuntimeAlt
substRuntimeAlts _ _ [] = []
substRuntimeAlts c argR (MkRuntimeAlt nm r : rest) =
    MkRuntimeAlt nm (substRTerm c argR r) : substRuntimeAlts c argR rest

checkUniqueSubst ::
    foreach (seen :: List Name) (c :: Nat) (argR :: RTerm) (xs :: List RuntimeAlt) ->
    checkUniqueRuntime seen xs :~: Just 'CheckOk ->
    checkUniqueRuntime seen (substRuntimeAlts c argR xs) :~: Just 'CheckOk
checkUniqueSubst _ _ _ [] Refl = Refl
checkUniqueSubst seen c argR (MkRuntimeAlt nm _ : rest) eq = case memName nm seen of
    True -> case eq of {}
    False -> checkUniqueSubst (nm : seen) c argR rest eq

findRuntimeAltSubst ::
    foreach (nm :: Name) (c :: Nat) (argR :: RTerm) (xs :: List RuntimeAlt) (r :: RTerm) ->
    findRuntimeAlt nm xs :~: Just r ->
    findRuntimeAlt nm (substRuntimeAlts c argR xs) :~: Just (substRTerm c argR r)
findRuntimeAltSubst _ _ _ [] _ eq = case eq of {}
findRuntimeAltSubst nm c argR (MkRuntimeAlt cname _ : rest) r eq = case sameName nm cname of
    True -> case eq of Refl -> Refl
    False -> findRuntimeAltSubst nm c argR rest r eq

orderRuntimeAltsAccSubst ::
    foreach (cnames :: List Name) (c :: Nat) (argR :: RTerm) (xs :: List RuntimeAlt) (alts :: List RTerm) ->
    orderRuntimeAltsAcc cnames xs :~: Just alts ->
    orderRuntimeAltsAcc cnames (substRuntimeAlts c argR xs) :~: Just (substRTerms c argR alts)
orderRuntimeAltsAccSubst [] _ _ _ _ eq = case eq of Refl -> Refl
orderRuntimeAltsAccSubst (cname : cnames) c argR xs _ eq = case findRuntimeAlt cname xs of
    Nothing -> case eq of {}
    Just r -> case orderRuntimeAltsAcc cnames xs of
        Nothing -> case eq of {}
        Just rest -> case eq of
            Refl -> case findRuntimeAltSubst cname c argR xs r Refl of
                Refl -> case orderRuntimeAltsAccSubst cnames c argR xs rest Refl of Refl -> Refl

orderRuntimeAltsSubst ::
    foreach (cnames :: List Name) (c :: Nat) (argR :: RTerm) (xs :: List RuntimeAlt) (alts :: List RTerm) ->
    orderRuntimeAlts cnames xs :~: Just alts ->
    orderRuntimeAlts cnames (substRuntimeAlts c argR xs) :~: Just (substRTerms c argR alts)
orderRuntimeAltsSubst cnames c argR xs alts eq = case checkUniqueRuntime [] xs of
    Nothing -> case eq of {}
    Just CheckOk -> case checkUniqueSubst [] c argR xs Refl of
        Refl -> orderRuntimeAltsAccSubst cnames c argR xs alts eq

runtimeConArgsShadowSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (mx :: Maybe Name) (suffix :: NameScope) (argR :: RTerm) (tags :: List SlotTag) (sargs :: List SConArg) (es :: List RTerm) ->
    ShadowedAt mx prefix ->
    ClosedRAt Zero argR ->
    runtimeConArgs sigEnv (appendNameScope prefix (mx : suffix)) tags sargs :~: Just es ->
    runtimeConArgs sigEnv (appendNameScope prefix suffix) tags sargs :~: Just (substRTerms (lenNameScope prefix) argR es)
runtimeConArgsShadowSubst _ _ _ _ _ [] [] _ _ _ eq = case eq of Refl -> Refl
runtimeConArgsShadowSubst sigEnv p mx s argR (TagTy : tags) (SArgTy _ : args) es sh cl eq = runtimeConArgsShadowSubst sigEnv p mx s argR tags args es sh cl eq
runtimeConArgsShadowSubst sigEnv p mx s argR (TagTyK : tags) (SArgTy _ : args) es sh cl eq = runtimeConArgsShadowSubst sigEnv p mx s argR tags args es sh cl eq
runtimeConArgsShadowSubst sigEnv p mx s argR (TagTyArr : tags) (SArgTy _ : args) es sh cl eq = runtimeConArgsShadowSubst sigEnv p mx s argR tags args es sh cl eq
runtimeConArgsShadowSubst sigEnv p mx s argR (TagCo : tags) (SArgCo _ : args) es sh cl eq = runtimeConArgsShadowSubst sigEnv p mx s argR tags args es sh cl eq
runtimeConArgsShadowSubst sigEnv p mx s argR (TagCo : tags) (SArgRCo _ : args) es sh cl eq = runtimeConArgsShadowSubst sigEnv p mx s argR tags args es sh cl eq
runtimeConArgsShadowSubst sigEnv p mx s argR (TagTm : tags) (SArgTm se : args) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r) Refl -> case inspect (runtimeConArgs sigEnv (appendNameScope p (mx : s)) tags) args of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just rs) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl Refl of
                    Refl -> case runtimeConArgsShadowSubst sigEnv p mx s argR tags args rs sh cl Refl of Refl -> Refl
runtimeConArgsShadowSubst sigEnv p mx s argR (TagPrim : tags) (SArgTm se : args) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r) Refl -> case inspect (runtimeConArgs sigEnv (appendNameScope p (mx : s)) tags) args of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just rs) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl Refl of
                    Refl -> case runtimeConArgsShadowSubst sigEnv p mx s argR tags args rs sh cl Refl of Refl -> Refl
runtimeConArgsShadowSubst _ _ _ _ _ [] (_ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTy : _) [] _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTy : _) (SArgCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTy : _) (SArgRCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTy : _) (SArgTm _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTyK : _) [] _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTyK : _) (SArgCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTyK : _) (SArgRCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTyK : _) (SArgTm _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTyArr : _) [] _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTyArr : _) (SArgCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTyArr : _) (SArgRCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTyArr : _) (SArgTm _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagCo : _) [] _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagCo : _) (SArgTy _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagCo : _) (SArgTm _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTm : _) [] _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTm : _) (SArgTy _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTm : _) (SArgCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagTm : _) (SArgRCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagPrim : _) [] _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagPrim : _) (SArgTy _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagPrim : _) (SArgCo _ : _) _ _ _ eq = case eq of {}
runtimeConArgsShadowSubst _ _ _ _ _ (TagPrim : _) (SArgRCo _ : _) _ _ _ eq = case eq of {}

runtimeAltsShadowSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (mx :: Maybe Name) (suffix :: NameScope) (argR :: RTerm) (cnames :: List Name) (cs :: List Con) (salts :: List SAlt) (xs :: List RuntimeAlt) ->
    ShadowedAt mx prefix ->
    ClosedRAt Zero argR ->
    runtimeAlts sigEnv (appendNameScope prefix (mx : suffix)) cnames cs salts :~: Just xs ->
    runtimeAlts sigEnv (appendNameScope prefix suffix) cnames cs salts :~: Just (substRuntimeAlts (lenNameScope prefix) argR xs)
runtimeAltsShadowSubst _ _ _ _ _ _ _ [] _ _ _ eq = case eq of Refl -> Refl
runtimeAltsShadowSubst sigEnv p mx s argR cnames cs (SAlt cname binders body : rest) _ sh cl eq =
    case inspect (findConSpec cname Zero cnames) cs of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just (MkConSpec _ slots)) Refl -> case inspect (extendAltNameScope slots (appendNameScope p (mx : s))) binders of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just bodySc) Refl -> case inspect (runtimeResolve sigEnv bodySc) body of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just bodyR) Refl -> case inspect (runtimeAlts sigEnv (appendNameScope p (mx : s)) cnames cs) rest of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just more) Refl -> case eq of
                        Refl -> case extendAltPush slots (appendNameScope p (mx : s)) binders bodySc Refl of
                            Refl -> case pushBindersAppend binders p (mx : s) of
                                Refl -> case extendAltTransfer slots (appendNameScope p (mx : s)) (appendNameScope p s) binders (appendNameScope (pushBinders binders p) (mx : s)) Refl of
                                    Refl -> case pushBindersAppend binders p s of
                                        Refl -> case extendAltLen slots p binders (pushBinders binders p) (extendAltTransfer slots (appendNameScope p (mx : s)) p binders (appendNameScope (pushBinders binders p) (mx : s)) Refl) of
                                            Refl -> case runtimeResolveShadowSubst sigEnv (pushBinders binders p) mx s argR body bodyR (shadowPushBinders binders mx p sh) cl Refl of
                                                Refl -> case substWrapAltBody slots (lenNameScope p) argR bodyR cl of
                                                    Refl -> case runtimeAltsShadowSubst sigEnv p mx s argR cnames cs rest more sh cl Refl of
                                                        Refl -> Refl

runtimeAltRsShadowSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (mx :: Maybe Name) (suffix :: NameScope) (argR :: RTerm) (cnames :: List Name) (cs :: List Con) (salts :: List SAltR) (xs :: List RuntimeAlt) ->
    ShadowedAt mx prefix ->
    ClosedRAt Zero argR ->
    runtimeAltRs sigEnv (appendNameScope prefix (mx : suffix)) cnames cs salts :~: Just xs ->
    runtimeAltRs sigEnv (appendNameScope prefix suffix) cnames cs salts :~: Just (substRuntimeAlts (lenNameScope prefix) argR xs)
runtimeAltRsShadowSubst _ _ _ _ _ _ _ [] _ _ _ eq = case eq of Refl -> Refl
runtimeAltRsShadowSubst sigEnv p mx s argR cnames cs (SAltR cname binders eqNm body : rest) _ sh cl eq =
    case inspect (findConSpec cname Zero cnames) cs of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just (MkConSpec _ slots)) Refl -> case inspect extractVanillaFields slots of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just fts) Refl -> case inspect (extendAltRNameScope fts (appendNameScope p (mx : s)) binders) eqNm of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just bodySc) Refl -> case inspect (runtimeResolve sigEnv bodySc) body of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just bodyR) Refl -> case inspect (runtimeAltRs sigEnv (appendNameScope p (mx : s)) cnames cs) rest of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just more) Refl -> case eq of
                            Refl -> case extendAltRPush fts (appendNameScope p (mx : s)) binders eqNm bodySc Refl of
                                Refl -> case pushBindersAppend binders p (mx : s) of
                                    Refl -> case extendAltRTransfer fts (appendNameScope p (mx : s)) (appendNameScope p s) binders eqNm (Just eqNm : appendNameScope (pushBinders binders p) (mx : s)) Refl of
                                        Refl -> case pushBindersAppend binders p s of
                                            Refl -> case extendAltRLen fts p binders eqNm (Just eqNm : pushBinders binders p) (extendAltRTransfer fts (appendNameScope p (mx : s)) p binders eqNm (Just eqNm : appendNameScope (pushBinders binders p) (mx : s)) Refl) of
                                                Refl -> case runtimeResolveShadowSubst sigEnv (Just eqNm : pushBinders binders p) mx s argR body bodyR (shadowStep mx (Just eqNm) (pushBinders binders p) (shadowPushBinders binders mx p sh)) cl Refl of
                                                    Refl -> case substWrapAltRBody fts (lenNameScope p) argR bodyR cl of
                                                        Refl -> case runtimeAltRsShadowSubst sigEnv p mx s argR cnames cs rest more sh cl Refl of
                                                            Refl -> Refl

runtimeExprsShadowSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (mx :: Maybe Name) (suffix :: NameScope) (argR :: RTerm) (ses :: List SExpr) (rs :: List RTerm) ->
    ShadowedAt mx prefix ->
    ClosedRAt Zero argR ->
    runtimeExprs sigEnv (appendNameScope prefix (mx : suffix)) ses :~: Just rs ->
    runtimeExprs sigEnv (appendNameScope prefix suffix) ses :~: Just (substRTerms (lenNameScope prefix) argR rs)
runtimeExprsShadowSubst _ _ _ _ _ [] _ _ _ eq = case eq of Refl -> Refl
runtimeExprsShadowSubst sigEnv p mx s argR (se : rest) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r) Refl -> case inspect (runtimeExprs sigEnv (appendNameScope p (mx : s))) rest of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just rs) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl Refl of
                    Refl -> case runtimeExprsShadowSubst sigEnv p mx s argR rest rs sh cl Refl of Refl -> Refl

runtimeLitAltsShadowSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (mx :: Maybe Name) (suffix :: NameScope) (argR :: RTerm) (slalts :: List SLitAlt) (rs :: List RTerm) ->
    ShadowedAt mx prefix ->
    ClosedRAt Zero argR ->
    runtimeLitAlts sigEnv (appendNameScope prefix (mx : suffix)) slalts :~: Just rs ->
    runtimeLitAlts sigEnv (appendNameScope prefix suffix) slalts :~: Just (substRTerms (Succ (lenNameScope prefix)) argR rs)
runtimeLitAltsShadowSubst _ _ _ _ _ [] _ _ _ eq = case eq of Refl -> Refl
runtimeLitAltsShadowSubst sigEnv p mx s argR (SLitAlt _ nm sbody : rest) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (mx : s))) sbody of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r) Refl -> case inspect (runtimeLitAlts sigEnv (appendNameScope p (mx : s))) rest of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just rs) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv (Just nm : p) mx s argR sbody r (shadowStep mx (Just nm) p sh) cl Refl of
                    Refl -> case runtimeLitAltsShadowSubst sigEnv p mx s argR rest rs sh cl Refl of Refl -> Refl

-- | Dropping an anonymous or shadowed binder commutes with 'substRTerm'.
runtimeResolveShadowSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (mx :: Maybe Name) (suffix :: NameScope) (argR :: RTerm) (se :: SExpr) (r :: RTerm) ->
    ShadowedAt mx prefix ->
    ClosedRAt Zero argR ->
    runtimeResolve sigEnv (appendNameScope prefix (mx : suffix)) se :~: Just r ->
    runtimeResolve sigEnv (appendNameScope prefix suffix) se :~: Just (substRTerm (lenNameScope prefix) argR r)
runtimeResolveShadowSubst _ p mx s argR (SEVar nm) _ sh _ eq =
    case inspect (lookupNameIdx nm) (appendNameScope p (mx : s)) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just k) Refl -> case eq of
            Refl -> case dropLookupShadow nm p mx s k argR sh Refl of
                MkDropLookupRes _ eqL eqS -> case eqL of
                    Refl -> case eqS of Refl -> Refl
runtimeResolveShadowSubst _ _ _ _ _ (SEMatch _) _ _ _ eq = case eq of Refl -> Refl
runtimeResolveShadowSubst _ _ _ _ _ SEMultOne _ _ _ eq = case eq of Refl -> Refl
runtimeResolveShadowSubst _ _ _ _ _ SEMultMany _ _ _ eq = case eq of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEMultMul se1 se2) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se1 of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r1) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se2 of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just r2) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se1 r1 sh cl Refl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se2 r2 sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SELam _ nm _ sb) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (mx : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case runtimeResolveShadowSubst sigEnv (Just nm : p) mx s argR sb b (shadowStep mx (Just nm) p sh) cl Refl of
                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SELamR _ _ nm _ sb) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (mx : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case runtimeResolveShadowSubst sigEnv (Just nm : p) mx s argR sb b (shadowStep mx (Just nm) p sh) cl Refl of
                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEIntAdd _ sf sa) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sf of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just f) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sa of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just a) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sf f sh cl Refl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sa a sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SESolo sf) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sf of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just field) Refl -> case eq of
            Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sf field sh cl Refl of
                Refl -> case shiftSubstRTerm Zero (lenNameScope p) LEZero argR field of
                    Refl -> case closedRShift Zero argR cl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECaseSolo sf sa) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sf of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just f) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sa of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just a) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sf f sh cl Refl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sa a sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEApp sf sa) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sf of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just f) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sa of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just a) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sf f sh cl Refl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sa a sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SETLam nm _ sb) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (mx : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case runtimeResolveShadowSubst sigEnv (Just nm : p) mx s argR sb b (shadowStep mx (Just nm) p sh) cl Refl of
                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SETApp se _) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just e) Refl -> case eq of
            Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se e sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECoLam mnm _ _ sb) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (mnm : appendNameScope p (mx : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case runtimeResolveShadowSubst sigEnv (mnm : p) mx s argR sb b (shadowStep mx mnm p sh) cl Refl of
                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECoLamR mnm _ _ sb) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (mnm : appendNameScope p (mx : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case runtimeResolveShadowSubst sigEnv (mnm : p) mx s argR sb b (shadowStep mx mnm p sh) cl Refl of
                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECoApp se _) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just e) Refl -> case eq of
            Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se e sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECoAppR se _) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just e) Refl -> case eq of
            Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se e sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECast se _) r sh cl eq = runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl eq
runtimeResolveShadowSubst sigEnv p mx s argR (SECastR se _) r sh cl eq = runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl eq
runtimeResolveShadowSubst sigEnv p mx s argR (SESubMult se _) r sh cl eq = runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl eq
runtimeResolveShadowSubst sigEnv p mx s argR (SECon cname _ sargs) _ sh cl eq =
    case inspect (lookupConMeta cname) (rawCons (sigEnvRaw sigEnv)) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just (MkConMeta _ _ _ True _)) Refl -> case eq of {}
        Reveal (Just (MkConMeta _ _ _ False tags)) Refl -> case inspect (runtimeConArgs sigEnv (appendNameScope p (mx : s)) tags) sargs of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just es) Refl -> case eq of
                Refl -> case runtimeConArgsShadowSubst sigEnv p mx s argR tags sargs es sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SENewWrap _ _ se) r sh cl eq = runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl eq
runtimeResolveShadowSubst sigEnv p mx s argR (SENewUnwrap _ _ se) r sh cl eq = runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl eq
runtimeResolveShadowSubst sigEnv p mx s argR (SECase _ sscrut sscrutTy _ salts) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAlts sigEnv (appendNameScope p (mx : s)) cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (orderRuntimeAlts cnames) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just alts) Refl -> case eq of
                                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sscrut scrut sh cl Refl of
                                    Refl -> case runtimeAltsShadowSubst sigEnv p mx s argR cnames cs salts resolved sh cl Refl of
                                        Refl -> case orderRuntimeAltsSubst cnames (lenNameScope p) argR resolved alts Refl of
                                            Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECaseR _ sscrut sscrutTy _ salts) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAltRs sigEnv (appendNameScope p (mx : s)) cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (orderRuntimeAlts cnames) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just alts) Refl -> case eq of
                                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sscrut scrut sh cl Refl of
                                    Refl -> case runtimeAltRsShadowSubst sigEnv p mx s argR cnames cs salts resolved sh cl Refl of
                                        Refl -> case orderRuntimeAltsSubst cnames (lenNameScope p) argR resolved alts Refl of
                                            Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECaseRaw _ _ sscrut _ salts) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (runtimeExprs sigEnv (appendNameScope p (mx : s))) salts of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just alts) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sscrut scrut sh cl Refl of
                    Refl -> case runtimeExprsShadowSubst sigEnv p mx s argR salts alts sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECaseRRaw _ _ _ sscrut _ _ salts) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (runtimeExprs sigEnv (appendNameScope p (mx : s))) salts of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just alts) Refl -> case eq of
                Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sscrut scrut sh cl Refl of
                    Refl -> case runtimeExprsShadowSubst sigEnv p mx s argR salts alts sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECaseMatch sscrut _ sm su) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sm of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just m) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) su of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just u) Refl -> case eq of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sscrut scrut sh cl Refl of
                        Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sm m sh cl Refl of
                            Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR su u sh cl Refl of Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SECaseLit sscrut _ slalts defNm sdef) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (runtimeLitAlts sigEnv (appendNameScope p (mx : s))) slalts of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just arms) Refl -> case inspect (runtimeResolve sigEnv (Just defNm : appendNameScope p (mx : s))) sdef of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just def) Refl -> case eq of
                    Refl -> case closedRShift Zero argR cl of
                        Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sscrut scrut sh cl Refl of
                            Refl -> case runtimeLitAltsShadowSubst sigEnv p mx s argR slalts arms sh cl Refl of
                                Refl -> case runtimeResolveShadowSubst sigEnv (Just defNm : p) mx s argR sdef def (shadowStep mx (Just defNm) p sh) cl Refl of
                                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SELet _ nm _ se1 se2) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) se1 of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just e1) Refl -> case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (mx : s))) se2 of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just e2) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR se1 e1 sh cl Refl of
                        Refl -> case runtimeResolveShadowSubst sigEnv (Just nm : p) mx s argR se2 e2 (shadowStep mx (Just nm) p sh) cl Refl of
                            Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEFix nm _ sb) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (mx : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case runtimeResolveShadowSubst sigEnv (Just nm : p) mx s argR sb b (shadowStep mx (Just nm) p sh) cl Refl of
                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEPack _ _ se) r sh cl eq = runtimeResolveShadowSubst sigEnv p mx s argR se r sh cl eq
runtimeResolveShadowSubst sigEnv p mx s argR (SEUnpack _ wnm xnm _ sp _ sbody) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sp of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just pR) Refl -> case inspect (runtimeResolve sigEnv (Just xnm : Just wnm : appendNameScope p (mx : s))) sbody of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just bodyR) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sp pR sh cl Refl of
                        Refl -> case runtimeResolveShadowSubst sigEnv (Just xnm : Just wnm : p) mx s argR sbody bodyR (shadowStep mx (Just xnm) (Just wnm : p) (shadowStep mx (Just wnm) p sh)) cl Refl of
                            Refl -> case substSubstRTerm (Succ Zero) (Succ (lenNameScope p)) (LESucc LEZero) argR RAbsurd bodyR of
                                Refl -> case closedRShift (Succ Zero) argR (closedRZeroTo (Succ Zero) argR cl) of
                                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEUnpackPack _ wnm xnm _ _ spayload sbody) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) spayload of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just pR) Refl -> case inspect (runtimeResolve sigEnv (Just xnm : Just wnm : appendNameScope p (mx : s))) sbody of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just bodyR) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR spayload pR sh cl Refl of
                        Refl -> case runtimeResolveShadowSubst sigEnv (Just xnm : Just wnm : p) mx s argR sbody bodyR (shadowStep mx (Just xnm) (Just wnm : p) (shadowStep mx (Just wnm) p sh)) cl Refl of
                            Refl -> case substSubstRTerm (Succ Zero) (Succ (lenNameScope p)) (LESucc LEZero) argR RAbsurd bodyR of
                                Refl -> case closedRShift (Succ Zero) argR (closedRZeroTo (Succ Zero) argR cl) of
                                    Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEUnpackCase wnm _ spkg _ sarms) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) spkg of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just pR) Refl -> case inspect (runtimeExprs sigEnv (Just wnm : appendNameScope p (mx : s))) sarms of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just armsR) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR spkg pR sh cl Refl of
                        Refl -> case runtimeExprsShadowSubst sigEnv (Just wnm : p) mx s argR sarms armsR (shadowStep mx (Just wnm) p sh) cl Refl of
                            Refl -> case substSubstRTerms Zero (lenNameScope p) LEZero argR RAbsurd armsR of
                                Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEUnpackNested w1 w2 _ spkg _ sarms) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) spkg of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just pR) Refl -> case inspect (runtimeExprs sigEnv (Just w2 : Just w1 : appendNameScope p (mx : s))) sarms of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just armsR) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR spkg pR sh cl Refl of
                        Refl -> case runtimeExprsShadowSubst sigEnv (Just w2 : Just w1 : p) mx s argR sarms armsR (shadowStep mx (Just w2) (Just w1 : p) (shadowStep mx (Just w1) p sh)) cl Refl of
                            Refl -> case substSubstRTerms Zero (lenNameScope p) LEZero argR RAbsurd (substRTerms (Succ Zero) RAbsurd armsR) of
                                Refl -> case substSubstRTerms (Succ Zero) (Succ (lenNameScope p)) (LESucc LEZero) argR RAbsurd armsR of
                                    Refl -> case closedRShift (Succ Zero) argR (closedRZeroTo (Succ Zero) argR cl) of
                                        Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEPrivateField _ _ scur) r sh cl eq =
    runtimeResolveShadowSubst sigEnv p mx s argR scur r sh cl eq
runtimeResolveShadowSubst sigEnv p mx s argR (SEObservedCase wnm onm _ sorig scur _ sarms) _ sh cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) sorig of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just origR) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (mx : s))) scur of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just curR) Refl -> case inspect (runtimeExprs sigEnv (Just onm : Just wnm : appendNameScope p (mx : s))) sarms of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just armsR) Refl -> case eq of
                    Refl -> case closedRShift Zero argR cl of
                        Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR sorig origR sh cl Refl of
                            Refl -> case runtimeResolveShadowSubst sigEnv p mx s argR scur curR sh cl Refl of
                                Refl -> case runtimeExprsShadowSubst sigEnv (Just onm : Just wnm : p) mx s argR sarms armsR (shadowStep mx (Just onm) (Just wnm : p) (shadowStep mx (Just wnm) p sh)) cl Refl of
                                    Refl -> case substSubstRTerms Zero (lenNameScope p) LEZero argR origR (substRTerms (Succ Zero) RAbsurd armsR) of
                                        Refl -> case substSubstRTerms (Succ Zero) (Succ (lenNameScope p)) (LESucc LEZero) argR RAbsurd armsR of
                                            Refl -> case closedRShift (Succ Zero) argR (closedRZeroTo (Succ Zero) argR cl) of
                                                Refl -> Refl
runtimeResolveShadowSubst sigEnv p mx s argR (SEObservedField _ scur _) r sh cl eq =
    runtimeResolveShadowSubst sigEnv p mx s argR scur r sh cl eq
runtimeResolveShadowSubst _ _ _ _ _ (SEAbsurd _ _) _ _ _ eq = case eq of Refl -> Refl
runtimeResolveShadowSubst _ _ _ _ _ (SELit _) _ _ _ eq = case eq of Refl -> Refl

runtimeConArgsSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (x :: Name) (suffix :: NameScope) (arg :: SExpr) (argR :: RTerm) (tags :: List SlotTag) (sargs :: List SConArg) (es :: List RTerm) ->
    memNameScope x prefix :~: False ->
    runtimeResolve sigEnv [] arg :~: Just argR ->
    ClosedRAt Zero argR ->
    runtimeConArgs sigEnv (appendNameScope prefix (Just x : suffix)) tags sargs :~: Just es ->
    runtimeConArgs sigEnv (appendNameScope prefix suffix) tags (substSConArgs x arg sargs) :~: Just (substRTerms (lenNameScope prefix) argR es)
runtimeConArgsSubst _ _ _ _ _ _ [] [] _ _ _ _ eq = case eq of Refl -> Refl
runtimeConArgsSubst sigEnv p x s arg argR (TagTy : tags) (SArgTy _ : args) es nf eqArg cl eq = runtimeConArgsSubst sigEnv p x s arg argR tags args es nf eqArg cl eq
runtimeConArgsSubst sigEnv p x s arg argR (TagTyK : tags) (SArgTy _ : args) es nf eqArg cl eq = runtimeConArgsSubst sigEnv p x s arg argR tags args es nf eqArg cl eq
runtimeConArgsSubst sigEnv p x s arg argR (TagTyArr : tags) (SArgTy _ : args) es nf eqArg cl eq = runtimeConArgsSubst sigEnv p x s arg argR tags args es nf eqArg cl eq
runtimeConArgsSubst sigEnv p x s arg argR (TagCo : tags) (SArgCo _ : args) es nf eqArg cl eq = runtimeConArgsSubst sigEnv p x s arg argR tags args es nf eqArg cl eq
runtimeConArgsSubst sigEnv p x s arg argR (TagCo : tags) (SArgRCo _ : args) es nf eqArg cl eq = runtimeConArgsSubst sigEnv p x s arg argR tags args es nf eqArg cl eq
runtimeConArgsSubst sigEnv p x s arg argR (TagTm : tags) (SArgTm se : args) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r) Refl -> case inspect (runtimeConArgs sigEnv (appendNameScope p (Just x : s)) tags) args of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just rs) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl Refl of
                    Refl -> case runtimeConArgsSubst sigEnv p x s arg argR tags args rs nf eqArg cl Refl of Refl -> Refl
runtimeConArgsSubst sigEnv p x s arg argR (TagPrim : tags) (SArgTm se : args) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r) Refl -> case inspect (runtimeConArgs sigEnv (appendNameScope p (Just x : s)) tags) args of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just rs) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl Refl of
                    Refl -> case runtimeConArgsSubst sigEnv p x s arg argR tags args rs nf eqArg cl Refl of Refl -> Refl
runtimeConArgsSubst _ _ _ _ _ _ [] (_ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTy : _) [] _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTy : _) (SArgCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTy : _) (SArgRCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTy : _) (SArgTm _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTyK : _) [] _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTyK : _) (SArgCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTyK : _) (SArgRCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTyK : _) (SArgTm _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTyArr : _) [] _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTyArr : _) (SArgCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTyArr : _) (SArgRCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTyArr : _) (SArgTm _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagCo : _) [] _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagCo : _) (SArgTy _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagCo : _) (SArgTm _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTm : _) [] _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTm : _) (SArgTy _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTm : _) (SArgCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagTm : _) (SArgRCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagPrim : _) [] _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagPrim : _) (SArgTy _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagPrim : _) (SArgCo _ : _) _ _ _ _ eq = case eq of {}
runtimeConArgsSubst _ _ _ _ _ _ (TagPrim : _) (SArgRCo _ : _) _ _ _ _ eq = case eq of {}

runtimeAltsSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (x :: Name) (suffix :: NameScope) (arg :: SExpr) (argR :: RTerm) (cnames :: List Name) (cs :: List Con) (salts :: List SAlt) (xs :: List RuntimeAlt) ->
    memNameScope x prefix :~: False ->
    runtimeResolve sigEnv [] arg :~: Just argR ->
    ClosedRAt Zero argR ->
    runtimeAlts sigEnv (appendNameScope prefix (Just x : suffix)) cnames cs salts :~: Just xs ->
    runtimeAlts sigEnv (appendNameScope prefix suffix) cnames cs (substSAlts x arg salts) :~: Just (substRuntimeAlts (lenNameScope prefix) argR xs)
runtimeAltsSubst _ _ _ _ _ _ _ _ [] _ _ _ _ eq = case eq of Refl -> Refl
runtimeAltsSubst sigEnv p x s arg argR cnames cs (SAlt cname binders body : rest) _ nf eqArg cl eq =
    case inspect (findConSpec cname Zero cnames) cs of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just (MkConSpec _ slots)) Refl -> case inspect (extendAltNameScope slots (appendNameScope p (Just x : s))) binders of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just bodySc) Refl -> case inspect (runtimeResolve sigEnv bodySc) body of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just bodyR) Refl -> case inspect (runtimeAlts sigEnv (appendNameScope p (Just x : s)) cnames cs) rest of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just more) Refl -> case eq of
                        Refl -> case extendAltPush slots (appendNameScope p (Just x : s)) binders bodySc Refl of
                            Refl -> case pushBindersAppend binders p (Just x : s) of
                                Refl -> case extendAltTransfer slots (appendNameScope p (Just x : s)) (appendNameScope p s) binders (appendNameScope (pushBinders binders p) (Just x : s)) Refl of
                                    Refl -> case pushBindersAppend binders p s of
                                        Refl -> case extendAltLen slots p binders (pushBinders binders p) (extendAltTransfer slots (appendNameScope p (Just x : s)) p binders (appendNameScope (pushBinders binders p) (Just x : s)) Refl) of
                                            Refl -> case substWrapAltBody slots (lenNameScope p) argR bodyR cl of
                                                Refl -> case memPushBinders x binders p of
                                                    eqMem -> case inspect (memName x) binders of
                                                        Reveal True Refl ->
                                                            case runtimeResolveShadowSubst sigEnv (pushBinders binders p) (Just x) s argR body bodyR (ShadowBound eqMem) cl Refl of
                                                                Refl -> case runtimeAltsSubst sigEnv p x s arg argR cnames cs rest more nf eqArg cl Refl of
                                                                    Refl -> Refl
                                                        Reveal False Refl -> case nf of
                                                            Refl -> case runtimeResolveSubst sigEnv (pushBinders binders p) x s arg argR body bodyR eqMem eqArg cl Refl of
                                                                Refl -> case runtimeAltsSubst sigEnv p x s arg argR cnames cs rest more Refl eqArg cl Refl of
                                                                    Refl -> Refl

runtimeAltRsSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (x :: Name) (suffix :: NameScope) (arg :: SExpr) (argR :: RTerm) (cnames :: List Name) (cs :: List Con) (salts :: List SAltR) (xs :: List RuntimeAlt) ->
    memNameScope x prefix :~: False ->
    runtimeResolve sigEnv [] arg :~: Just argR ->
    ClosedRAt Zero argR ->
    runtimeAltRs sigEnv (appendNameScope prefix (Just x : suffix)) cnames cs salts :~: Just xs ->
    runtimeAltRs sigEnv (appendNameScope prefix suffix) cnames cs (substSAltRs x arg salts) :~: Just (substRuntimeAlts (lenNameScope prefix) argR xs)
runtimeAltRsSubst _ _ _ _ _ _ _ _ [] _ _ _ _ eq = case eq of Refl -> Refl
runtimeAltRsSubst sigEnv p x s arg argR cnames cs (SAltR cname binders eqNm body : rest) _ nf eqArg cl eq =
    case inspect (findConSpec cname Zero cnames) cs of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just (MkConSpec _ slots)) Refl -> case inspect extractVanillaFields slots of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just fts) Refl -> case inspect (extendAltRNameScope fts (appendNameScope p (Just x : s)) binders) eqNm of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just bodySc) Refl -> case inspect (runtimeResolve sigEnv bodySc) body of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just bodyR) Refl -> case inspect (runtimeAltRs sigEnv (appendNameScope p (Just x : s)) cnames cs) rest of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just more) Refl -> case eq of
                            Refl -> case extendAltRPush fts (appendNameScope p (Just x : s)) binders eqNm bodySc Refl of
                                Refl -> case pushBindersAppend binders p (Just x : s) of
                                    Refl -> case extendAltRTransfer fts (appendNameScope p (Just x : s)) (appendNameScope p s) binders eqNm (Just eqNm : appendNameScope (pushBinders binders p) (Just x : s)) Refl of
                                        Refl -> case pushBindersAppend binders p s of
                                            Refl -> case extendAltRLen fts p binders eqNm (Just eqNm : pushBinders binders p) (extendAltRTransfer fts (appendNameScope p (Just x : s)) p binders eqNm (Just eqNm : appendNameScope (pushBinders binders p) (Just x : s)) Refl) of
                                                Refl -> case substWrapAltRBody fts (lenNameScope p) argR bodyR cl of
                                                    Refl -> case memPushBinders x binders p of
                                                        eqMem -> case inspect (memName x) binders of
                                                            Reveal True Refl ->
                                                                case runtimeResolveShadowSubst sigEnv (Just eqNm : pushBinders binders p) (Just x) s argR body bodyR (shadowStep (Just x) (Just eqNm) (pushBinders binders p) (ShadowBound eqMem)) cl Refl of
                                                                    Refl -> case runtimeAltRsSubst sigEnv p x s arg argR cnames cs rest more nf eqArg cl Refl of
                                                                        Refl -> Refl
                                                            Reveal False Refl -> case inspect (sameName x) eqNm of
                                                                Reveal True Refl ->
                                                                    case runtimeResolveShadowSubst sigEnv (Just eqNm : pushBinders binders p) (Just x) s argR body bodyR (ShadowBound Refl) cl Refl of
                                                                        Refl -> case runtimeAltRsSubst sigEnv p x s arg argR cnames cs rest more nf eqArg cl Refl of
                                                                            Refl -> Refl
                                                                Reveal False Refl -> case nf of
                                                                    Refl -> case runtimeResolveSubst sigEnv (Just eqNm : pushBinders binders p) x s arg argR body bodyR eqMem eqArg cl Refl of
                                                                        Refl -> case runtimeAltRsSubst sigEnv p x s arg argR cnames cs rest more Refl eqArg cl Refl of
                                                                            Refl -> Refl

litAltKeysSubst :: foreach (x :: Name) (arg :: SExpr) (slalts :: List SLitAlt) -> litAltKeys (substSLitAlts x arg slalts) :~: litAltKeys slalts
litAltKeysSubst _ _ [] = Refl
litAltKeysSubst x arg (SLitAlt _ _ _ : rest) = case litAltKeysSubst x arg rest of Refl -> Refl

runtimeExprsSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (x :: Name) (suffix :: NameScope) (arg :: SExpr) (argR :: RTerm) (ses :: List SExpr) (rs :: List RTerm) ->
    memNameScope x prefix :~: False ->
    runtimeResolve sigEnv [] arg :~: Just argR ->
    ClosedRAt Zero argR ->
    runtimeExprs sigEnv (appendNameScope prefix (Just x : suffix)) ses :~: Just rs ->
    runtimeExprs sigEnv (appendNameScope prefix suffix) (substSExprs x arg ses) :~: Just (substRTerms (lenNameScope prefix) argR rs)
runtimeExprsSubst _ _ _ _ _ _ [] _ _ _ _ eq = case eq of Refl -> Refl
runtimeExprsSubst sigEnv p x s arg argR (se : rest) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r) Refl -> case inspect (runtimeExprs sigEnv (appendNameScope p (Just x : s))) rest of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just rs) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl Refl of
                    Refl -> case runtimeExprsSubst sigEnv p x s arg argR rest rs nf eqArg cl Refl of Refl -> Refl

runtimeLitAltsSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (x :: Name) (suffix :: NameScope) (arg :: SExpr) (argR :: RTerm) (slalts :: List SLitAlt) (rs :: List RTerm) ->
    memNameScope x prefix :~: False ->
    runtimeResolve sigEnv [] arg :~: Just argR ->
    ClosedRAt Zero argR ->
    runtimeLitAlts sigEnv (appendNameScope prefix (Just x : suffix)) slalts :~: Just rs ->
    runtimeLitAlts sigEnv (appendNameScope prefix suffix) (substSLitAlts x arg slalts) :~: Just (substRTerms (Succ (lenNameScope prefix)) argR rs)
runtimeLitAltsSubst _ _ _ _ _ _ [] _ _ _ _ eq = case eq of Refl -> Refl
runtimeLitAltsSubst sigEnv p x s arg argR (SLitAlt _ nm sbody : rest) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (Just x : s))) sbody of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r) Refl -> case inspect (runtimeLitAlts sigEnv (appendNameScope p (Just x : s))) rest of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just rs) Refl -> case eq of
                Refl -> case sameName x nm of
                    True ->
                        case runtimeResolveShadowSubst sigEnv (Just nm : p) (Just x) s argR sbody r (ShadowBound Refl) cl Refl of
                            Refl -> case runtimeLitAltsSubst sigEnv p x s arg argR rest rs nf eqArg cl Refl of Refl -> Refl
                    False ->
                        case runtimeResolveSubst sigEnv (Just nm : p) x s arg argR sbody r nf eqArg cl Refl of
                            Refl -> case runtimeLitAltsSubst sigEnv p x s arg argR rest rs nf eqArg cl Refl of Refl -> Refl

-- | Main substitution commutation theorem: closed named substitution commutes with 'runtimeResolve'.
runtimeResolveSubst ::
    foreach (sigEnv :: SigEnv) (prefix :: NameScope) (x :: Name) (suffix :: NameScope) (arg :: SExpr) (argR :: RTerm) (se :: SExpr) (r :: RTerm) ->
    memNameScope x prefix :~: False ->
    runtimeResolve sigEnv [] arg :~: Just argR ->
    ClosedRAt Zero argR ->
    runtimeResolve sigEnv (appendNameScope prefix (Just x : suffix)) se :~: Just r ->
    runtimeResolve sigEnv (appendNameScope prefix suffix) (substSExpr x arg se) :~: Just (substRTerm (lenNameScope prefix) argR r)
runtimeResolveSubst sigEnv p x s arg argR (SEVar nm) _ nf eqArg _ eq =
    case inspect (lookupNameIdx nm) (appendNameScope p (Just x : s)) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just k) Refl -> case eq of
            Refl -> case sameName x nm of
                True -> case sameNameTrue x nm Refl of
                    Refl -> case dropLookupHit x Zero p s k nf Refl of
                        Refl -> case thickEq (lenNameScope p) of
                            Refl -> runtimeResolveWeakenRight sigEnv [] (appendNameScope p s) arg argR eqArg
                False -> case sameNameSym x nm of
                    Refl -> case dropLookupNeq nm Zero p x s k argR Refl Refl of
                        MkDropLookupRes _ eqL eqS -> case eqL of
                            Refl -> case eqS of Refl -> Refl
runtimeResolveSubst _ _ _ _ _ _ (SEMatch _) _ _ _ _ eq = case eq of Refl -> Refl
runtimeResolveSubst _ _ _ _ _ _ SEMultOne _ _ _ _ eq = case eq of Refl -> Refl
runtimeResolveSubst _ _ _ _ _ _ SEMultMany _ _ _ _ eq = case eq of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEMultMul se1 se2) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se1 of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just r1) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se2 of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just r2) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR se1 r1 nf eqArg cl Refl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR se2 r2 nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SELam _ nm _ sb) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (Just x : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case sameName x nm of
                    True -> case runtimeResolveShadowSubst sigEnv (Just nm : p) (Just x) s argR sb b (ShadowBound Refl) cl Refl of
                        Refl -> Refl
                    False -> case runtimeResolveSubst sigEnv (Just nm : p) x s arg argR sb b nf eqArg cl Refl of
                        Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SELamR _ _ nm _ sb) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (Just x : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case sameName x nm of
                    True -> case runtimeResolveShadowSubst sigEnv (Just nm : p) (Just x) s argR sb b (ShadowBound Refl) cl Refl of
                        Refl -> Refl
                    False -> case runtimeResolveSubst sigEnv (Just nm : p) x s arg argR sb b nf eqArg cl Refl of
                        Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEIntAdd _ sf sa) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sf of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just f) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sa of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just a) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR sf f nf eqArg cl Refl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR sa a nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SESolo sf) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sf of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just field) Refl -> case eq of
            Refl -> case runtimeResolveSubst sigEnv p x s arg argR sf field nf eqArg cl Refl of
                Refl -> case shiftSubstRTerm Zero (lenNameScope p) LEZero argR field of
                    Refl -> case closedRShift Zero argR cl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECaseSolo sf sa) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sf of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just f) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sa of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just a) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR sf f nf eqArg cl Refl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR sa a nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEApp sf sa) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sf of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just f) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sa of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just a) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR sf f nf eqArg cl Refl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR sa a nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SETLam nm _ sb) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (Just x : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case sameName x nm of
                    True -> case runtimeResolveShadowSubst sigEnv (Just nm : p) (Just x) s argR sb b (ShadowBound Refl) cl Refl of
                        Refl -> Refl
                    False -> case runtimeResolveSubst sigEnv (Just nm : p) x s arg argR sb b nf eqArg cl Refl of
                        Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SETApp se _) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just e) Refl -> case eq of
            Refl -> case runtimeResolveSubst sigEnv p x s arg argR se e nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECoLam mnm _ _ sb) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (mnm : appendNameScope p (Just x : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case mnm of
                    Nothing -> case runtimeResolveSubst sigEnv (Nothing : p) x s arg argR sb b nf eqArg cl Refl of
                        Refl -> Refl
                    Just c -> case sameName x c of
                        True -> case runtimeResolveShadowSubst sigEnv (Just c : p) (Just x) s argR sb b (ShadowBound Refl) cl Refl of
                            Refl -> Refl
                        False -> case runtimeResolveSubst sigEnv (Just c : p) x s arg argR sb b nf eqArg cl Refl of
                            Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECoLamR mnm _ _ sb) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (mnm : appendNameScope p (Just x : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case mnm of
                    Nothing -> case runtimeResolveSubst sigEnv (Nothing : p) x s arg argR sb b nf eqArg cl Refl of
                        Refl -> Refl
                    Just c -> case sameName x c of
                        True -> case runtimeResolveShadowSubst sigEnv (Just c : p) (Just x) s argR sb b (ShadowBound Refl) cl Refl of
                            Refl -> Refl
                        False -> case runtimeResolveSubst sigEnv (Just c : p) x s arg argR sb b nf eqArg cl Refl of
                            Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECoApp se _) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just e) Refl -> case eq of
            Refl -> case runtimeResolveSubst sigEnv p x s arg argR se e nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECoAppR se _) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just e) Refl -> case eq of
            Refl -> case runtimeResolveSubst sigEnv p x s arg argR se e nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECast se _) r nf eqArg cl eq =
    runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl eq
runtimeResolveSubst sigEnv p x s arg argR (SECastR se _) r nf eqArg cl eq =
    runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl eq
runtimeResolveSubst sigEnv p x s arg argR (SESubMult se _) r nf eqArg cl eq =
    runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl eq
runtimeResolveSubst sigEnv p x s arg argR (SECon cname _ sargs) _ nf eqArg cl eq =
    case inspect (lookupConMeta cname) (rawCons (sigEnvRaw sigEnv)) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just (MkConMeta _ _ _ True _)) Refl -> case eq of {}
        Reveal (Just (MkConMeta _ _ _ False tags)) Refl -> case inspect (runtimeConArgs sigEnv (appendNameScope p (Just x : s)) tags) sargs of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just es) Refl -> case eq of
                Refl -> case runtimeConArgsSubst sigEnv p x s arg argR tags sargs es nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SENewWrap _ _ se) r nf eqArg cl eq =
    runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl eq
runtimeResolveSubst sigEnv p x s arg argR (SENewUnwrap _ _ se) r nf eqArg cl eq =
    runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl eq
runtimeResolveSubst sigEnv p x s arg argR (SECase _ sscrut sscrutTy _ salts) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAlts sigEnv (appendNameScope p (Just x : s)) cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (orderRuntimeAlts cnames) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just alts) Refl -> case eq of
                                Refl -> case runtimeResolveSubst sigEnv p x s arg argR sscrut scrut nf eqArg cl Refl of
                                    Refl -> case runtimeAltsSubst sigEnv p x s arg argR cnames cs salts resolved nf eqArg cl Refl of
                                        Refl -> case orderRuntimeAltsSubst cnames (lenNameScope p) argR resolved alts Refl of
                                            Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECaseR _ sscrut sscrutTy _ salts) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) sscrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAltRs sigEnv (appendNameScope p (Just x : s)) cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (orderRuntimeAlts cnames) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just alts) Refl -> case eq of
                                Refl -> case runtimeResolveSubst sigEnv p x s arg argR sscrut scrut nf eqArg cl Refl of
                                    Refl -> case runtimeAltRsSubst sigEnv p x s arg argR cnames cs salts resolved nf eqArg cl Refl of
                                        Refl -> case orderRuntimeAltsSubst cnames (lenNameScope p) argR resolved alts Refl of
                                            Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECaseRaw _ _ sscrut _ salts) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (runtimeExprs sigEnv (appendNameScope p (Just x : s))) salts of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just alts) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR sscrut scrut nf eqArg cl Refl of
                    Refl -> case runtimeExprsSubst sigEnv p x s arg argR salts alts nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECaseRRaw _ _ _ sscrut _ _ salts) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (runtimeExprs sigEnv (appendNameScope p (Just x : s))) salts of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just alts) Refl -> case eq of
                Refl -> case runtimeResolveSubst sigEnv p x s arg argR sscrut scrut nf eqArg cl Refl of
                    Refl -> case runtimeExprsSubst sigEnv p x s arg argR salts alts nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECaseMatch sscrut _ sm su) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sm of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just m) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) su of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just u) Refl -> case eq of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR sscrut scrut nf eqArg cl Refl of
                        Refl -> case runtimeResolveSubst sigEnv p x s arg argR sm m nf eqArg cl Refl of
                            Refl -> case runtimeResolveSubst sigEnv p x s arg argR su u nf eqArg cl Refl of Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SECaseLit sscrut _ slalts defNm sdef) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sscrut of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just scrut) Refl -> case inspect (runtimeLitAlts sigEnv (appendNameScope p (Just x : s))) slalts of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just arms) Refl -> case inspect (runtimeResolve sigEnv (Just defNm : appendNameScope p (Just x : s))) sdef of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just def) Refl -> case eq of
                    Refl -> case closedRShift Zero argR cl of
                        Refl -> case litAltKeysSubst x arg slalts of
                            Refl -> case runtimeResolveSubst sigEnv p x s arg argR sscrut scrut nf eqArg cl Refl of
                                Refl -> case runtimeLitAltsSubst sigEnv p x s arg argR slalts arms nf eqArg cl Refl of
                                    Refl -> case sameName x defNm of
                                        True ->
                                            case runtimeResolveShadowSubst sigEnv (Just defNm : p) (Just x) s argR sdef def (ShadowBound Refl) cl Refl of
                                                Refl -> Refl
                                        False ->
                                            case runtimeResolveSubst sigEnv (Just defNm : p) x s arg argR sdef def nf eqArg cl Refl of
                                                Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SELet _ nm _ se1 se2) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) se1 of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just e1) Refl -> case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (Just x : s))) se2 of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just e2) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR se1 e1 nf eqArg cl Refl of
                        Refl -> case sameName x nm of
                            True -> case runtimeResolveShadowSubst sigEnv (Just nm : p) (Just x) s argR se2 e2 (ShadowBound Refl) cl Refl of
                                Refl -> Refl
                            False -> case runtimeResolveSubst sigEnv (Just nm : p) x s arg argR se2 e2 nf eqArg cl Refl of
                                Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEFix nm _ sb) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (Just nm : appendNameScope p (Just x : s))) sb of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just b) Refl -> case eq of
            Refl -> case closedRShift Zero argR cl of
                Refl -> case sameName x nm of
                    True -> case runtimeResolveShadowSubst sigEnv (Just nm : p) (Just x) s argR sb b (ShadowBound Refl) cl Refl of
                        Refl -> Refl
                    False -> case runtimeResolveSubst sigEnv (Just nm : p) x s arg argR sb b nf eqArg cl Refl of
                        Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEPack _ _ se) r nf eqArg cl eq =
    runtimeResolveSubst sigEnv p x s arg argR se r nf eqArg cl eq
runtimeResolveSubst sigEnv p x s arg argR (SEUnpack _ wnm xnm _ sp _ sbody) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sp of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just pR) Refl -> case inspect (runtimeResolve sigEnv (Just xnm : Just wnm : appendNameScope p (Just x : s))) sbody of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just bodyR) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR sp pR nf eqArg cl Refl of
                        Refl -> case substSubstRTerm (Succ Zero) (Succ (lenNameScope p)) (LESucc LEZero) argR RAbsurd bodyR of
                            Refl -> case closedRShift (Succ Zero) argR (closedRZeroTo (Succ Zero) argR cl) of
                                Refl -> case sameName x wnm of
                                    True ->
                                        case runtimeResolveShadowSubst sigEnv (Just xnm : Just wnm : p) (Just x) s argR sbody bodyR (shadowStep (Just x) (Just xnm) (Just wnm : p) (ShadowBound Refl)) cl Refl of
                                            Refl -> Refl
                                    False -> case sameName x xnm of
                                        True ->
                                            case runtimeResolveShadowSubst sigEnv (Just xnm : Just wnm : p) (Just x) s argR sbody bodyR (ShadowBound Refl) cl Refl of
                                                Refl -> Refl
                                        False ->
                                            case runtimeResolveSubst sigEnv (Just xnm : Just wnm : p) x s arg argR sbody bodyR nf eqArg cl Refl of
                                                Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEUnpackPack _ wnm xnm _ _ spayload sbody) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) spayload of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just pR) Refl -> case inspect (runtimeResolve sigEnv (Just xnm : Just wnm : appendNameScope p (Just x : s))) sbody of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just bodyR) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR spayload pR nf eqArg cl Refl of
                        Refl -> case substSubstRTerm (Succ Zero) (Succ (lenNameScope p)) (LESucc LEZero) argR RAbsurd bodyR of
                            Refl -> case closedRShift (Succ Zero) argR (closedRZeroTo (Succ Zero) argR cl) of
                                Refl -> case sameName x wnm of
                                    True ->
                                        case runtimeResolveShadowSubst sigEnv (Just xnm : Just wnm : p) (Just x) s argR sbody bodyR (shadowStep (Just x) (Just xnm) (Just wnm : p) (ShadowBound Refl)) cl Refl of
                                            Refl -> Refl
                                    False -> case sameName x xnm of
                                        True ->
                                            case runtimeResolveShadowSubst sigEnv (Just xnm : Just wnm : p) (Just x) s argR sbody bodyR (ShadowBound Refl) cl Refl of
                                                Refl -> Refl
                                        False ->
                                            case runtimeResolveSubst sigEnv (Just xnm : Just wnm : p) x s arg argR sbody bodyR nf eqArg cl Refl of
                                                Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEUnpackCase wnm _ spkg _ sarms) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) spkg of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just pR) Refl -> case inspect (runtimeExprs sigEnv (Just wnm : appendNameScope p (Just x : s))) sarms of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just armsR) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR spkg pR nf eqArg cl Refl of
                        Refl -> case substSubstRTerms Zero (lenNameScope p) LEZero argR RAbsurd armsR of
                            Refl -> case sameName x wnm of
                                True ->
                                    case runtimeExprsShadowSubst sigEnv (Just wnm : p) (Just x) s argR sarms armsR (ShadowBound Refl) cl Refl of
                                        Refl -> Refl
                                False ->
                                    case runtimeExprsSubst sigEnv (Just wnm : p) x s arg argR sarms armsR nf eqArg cl Refl of
                                        Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEUnpackNested w1 w2 _ spkg _ sarms) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) spkg of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just pR) Refl -> case inspect (runtimeExprs sigEnv (Just w2 : Just w1 : appendNameScope p (Just x : s))) sarms of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just armsR) Refl -> case eq of
                Refl -> case closedRShift Zero argR cl of
                    Refl -> case runtimeResolveSubst sigEnv p x s arg argR spkg pR nf eqArg cl Refl of
                        Refl -> case substSubstRTerms Zero (lenNameScope p) LEZero argR RAbsurd (substRTerms (Succ Zero) RAbsurd armsR) of
                            Refl -> case substSubstRTerms (Succ Zero) (Succ (lenNameScope p)) (LESucc LEZero) argR RAbsurd armsR of
                                Refl -> case closedRShift (Succ Zero) argR (closedRZeroTo (Succ Zero) argR cl) of
                                    Refl -> case sameName x w1 of
                                        True ->
                                            case runtimeExprsShadowSubst sigEnv (Just w2 : Just w1 : p) (Just x) s argR sarms armsR (shadowStep (Just x) (Just w2) (Just w1 : p) (ShadowBound Refl)) cl Refl of
                                                Refl -> Refl
                                        False -> case sameName x w2 of
                                            True ->
                                                case runtimeExprsShadowSubst sigEnv (Just w2 : Just w1 : p) (Just x) s argR sarms armsR (ShadowBound Refl) cl Refl of
                                                    Refl -> Refl
                                            False ->
                                                case runtimeExprsSubst sigEnv (Just w2 : Just w1 : p) x s arg argR sarms armsR nf eqArg cl Refl of
                                                    Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEPrivateField _ _ scur) r nf eqArg cl eq =
    runtimeResolveSubst sigEnv p x s arg argR scur r nf eqArg cl eq
runtimeResolveSubst sigEnv p x s arg argR (SEObservedCase wnm onm _ sorig scur _ sarms) _ nf eqArg cl eq =
    case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) sorig of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just origR) Refl -> case inspect (runtimeResolve sigEnv (appendNameScope p (Just x : s))) scur of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just curR) Refl -> case inspect (runtimeExprs sigEnv (Just onm : Just wnm : appendNameScope p (Just x : s))) sarms of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just armsR) Refl -> case eq of
                    Refl -> case closedRShift Zero argR cl of
                        Refl -> case runtimeResolveSubst sigEnv p x s arg argR sorig origR nf eqArg cl Refl of
                            Refl -> case runtimeResolveSubst sigEnv p x s arg argR scur curR nf eqArg cl Refl of
                                Refl -> case substSubstRTerms Zero (lenNameScope p) LEZero argR origR (substRTerms (Succ Zero) RAbsurd armsR) of
                                    Refl -> case substSubstRTerms (Succ Zero) (Succ (lenNameScope p)) (LESucc LEZero) argR RAbsurd armsR of
                                        Refl -> case closedRShift (Succ Zero) argR (closedRZeroTo (Succ Zero) argR cl) of
                                            Refl -> case sameName x wnm of
                                                True ->
                                                    case runtimeExprsShadowSubst sigEnv (Just onm : Just wnm : p) (Just x) s argR sarms armsR (shadowStep (Just x) (Just onm) (Just wnm : p) (ShadowBound Refl)) cl Refl of
                                                        Refl -> Refl
                                                False -> case sameName x onm of
                                                    True ->
                                                        case runtimeExprsShadowSubst sigEnv (Just onm : Just wnm : p) (Just x) s argR sarms armsR (ShadowBound Refl) cl Refl of
                                                            Refl -> Refl
                                                    False ->
                                                        case runtimeExprsSubst sigEnv (Just onm : Just wnm : p) x s arg argR sarms armsR nf eqArg cl Refl of
                                                            Refl -> Refl
runtimeResolveSubst sigEnv p x s arg argR (SEObservedField _ scur _) r nf eqArg cl eq =
    runtimeResolveSubst sigEnv p x s arg argR scur r nf eqArg cl eq
runtimeResolveSubst _ _ _ _ _ _ (SEAbsurd _ _) _ _ _ _ eq = case eq of Refl -> Refl
runtimeResolveSubst _ _ _ _ _ _ (SELit _) _ _ _ _ eq = case eq of Refl -> Refl

--------------------------------------------------------------------------------
-- Direct named call-by-name operational semantics (SurfaceStep)
--------------------------------------------------------------------------------

-- | Evidence that a slot-tag sequence contains no strict primitive field ('TagPrim').
type NoPrimTags :: List SlotTag -> Type
data NoPrimTags tags where
    NPTNil :: NoPrimTags []
    NPTErased :: ErasedSlot t -> NoPrimTags tags -> NoPrimTags (t : tags)
    NPTTm :: NoPrimTags tags -> NoPrimTags (TagTm : tags)

-- | Witness locating a named arm in an ordinary surface 'SECase'.
type FindSAlt :: Name -> List SAlt -> List Name -> SExpr -> Type
data FindSAlt cname alts binders body where
    FSAHere :: FindSAlt cname ('SAlt cname binders body : rest) binders body
    FSAThere :: FindSAlt cname rest binders body -> FindSAlt cname (alt : rest) binders body

-- | Witness locating a named arm in a retained surface 'SECaseR'.
type FindSAltR :: Name -> List SAltR -> List Name -> Name -> SExpr -> Type
data FindSAltR cname alts binders eqNm body where
    FSARHere :: FindSAltR cname ('SAltR cname binders eqNm body : rest) binders eqNm body
    FSARThere :: FindSAltR cname rest binders eqNm body -> FindSAltR cname (alt : rest) binders eqNm body

-- | Direct named call-by-name single-step operational semantics on 'SExpr'.
type SurfaceStep :: SigEnv -> SExpr -> SExpr -> Type
data SurfaceStep sigEnv e1 e2 where
    SSBeta :: SurfaceStep sigEnv (SEApp (SELam mp x a b) arg) (substSExpr x arg b)
    SSBetaR :: SurfaceStep sigEnv (SEApp (SELamR vis mp x a b) arg) (substSExpr x arg b)
    SSTBeta :: SurfaceStep sigEnv (SETApp (SETLam a k b) t) (substSExpr a (SEAbsurd STMatchability (SCoRefl STMatchability)) b)
    SSCoBeta :: SurfaceStep sigEnv (SECoApp (SECoLam mnm l r b) c) (substMaybeSExpr mnm (SEAbsurd STMatchability (SCoRefl STMatchability)) b)
    SSCoBetaR :: SurfaceStep sigEnv (SECoAppR (SECoLamR mnm l r b) rc) (substMaybeSExpr mnm (SEAbsurd STMatchability (SCoRefl STMatchability)) b)
    SSCast :: SurfaceStep sigEnv (SECast e c) e
    SSCastR :: SurfaceStep sigEnv (SECastR e rc) e
    SSSubMult :: SurfaceStep sigEnv (SESubMult e sc) e
    SSNewWrap :: SurfaceStep sigEnv (SENewWrap nm ts e) e
    SSNewUnwrap :: SurfaceStep sigEnv (SENewUnwrap nm ts e) e
    SSPack :: SurfaceStep sigEnv (SEPack s w e) e
    SSUnpack :: SurfaceStep sigEnv (SEUnpack q wnm xnm s p r body) (SELet q xnm s p (substUnder (xnm : []) wnm (SEAbsurd STMatchability (SCoRefl STMatchability)) body))
    SSLet :: SurfaceStep sigEnv (SELet mp x a e1 e2) (substSExpr x e1 e2)
    SSFix :: SurfaceStep sigEnv (SEFix x a b) (substSExpr x (SEFix x a b) b)
    SSCase ::
        forall sigEnv q ts args resTy alts d j tags params cs tnm cnames slots binders body.
        foreach (cname :: Name) (scrutTy :: STy) ->
        sTyHeadCon (sigEnvRaw sigEnv) scrutTy :~: Just d ->
        lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d j False tags) ->
        lookupDeclAt (sigEnvSig sigEnv) d :~: Just (MkDecl params cs) ->
        lookupTypeByIdx d (rawTypes (sigEnvRaw sigEnv)) :~: Just (MkTypeMeta tnm d DeclData cnames) ->
        findConSpec cname Zero cnames cs :~: Just (MkConSpec j slots) ->
        slotTagsOfSlots slots :~: tags ->
        NoPrimTags tags ->
        FindSAlt cname alts binders body ->
        SurfaceStep sigEnv (SECase q (SECon cname ts args) scrutTy resTy alts) (substConArgs binders args body)
    SSCaseR ::
        forall sigEnv q ts args resTy alts d j tags params cs tnm cnames slots fts binders eqNm body.
        foreach (cname :: Name) (scrutTy :: STy) ->
        sTyHeadCon (sigEnvRaw sigEnv) scrutTy :~: Just d ->
        lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d j False tags) ->
        lookupDeclAt (sigEnvSig sigEnv) d :~: Just (MkDecl params cs) ->
        lookupTypeByIdx d (rawTypes (sigEnvRaw sigEnv)) :~: Just (MkTypeMeta tnm d DeclData cnames) ->
        findConSpec cname Zero cnames cs :~: Just (MkConSpec j slots) ->
        extractVanillaFields slots :~: Just fts ->
        slotTagsOfSlots slots :~: tags ->
        FindSAltR cname alts binders eqNm body ->
        SurfaceStep sigEnv (SECaseR q (SECon cname ts args) scrutTy resTy alts) (substSExpr eqNm (SEAbsurd STMatchability (SCoRefl STMatchability)) (substConArgsUnder (eqNm : []) binders args body))
    SSCaseSolo :: SurfaceStep sigEnv (SECaseSolo (SESolo field) arm) (SEApp arm field)
    SSCaseSoloScrut :: SurfaceStep sigEnv p p' -> SurfaceStep sigEnv (SECaseSolo p arm) (SECaseSolo p' arm)
    SSAppL :: SurfaceStep sigEnv f f' -> SurfaceStep sigEnv (SEApp f e) (SEApp f' e)
    SSTAppL :: SurfaceStep sigEnv e e' -> SurfaceStep sigEnv (SETApp e t) (SETApp e' t)
    SSCoAppL :: SurfaceStep sigEnv e e' -> SurfaceStep sigEnv (SECoApp e c) (SECoApp e' c)
    SSCoAppRL :: SurfaceStep sigEnv e e' -> SurfaceStep sigEnv (SECoAppR e rc) (SECoAppR e' rc)
    SSCaseScrut :: SurfaceStep sigEnv e e' -> SurfaceStep sigEnv (SECase q e st rt alts) (SECase q e' st rt alts)
    SSCaseRScrut :: SurfaceStep sigEnv e e' -> SurfaceStep sigEnv (SECaseR q e st rt alts) (SECaseR q e' st rt alts)

-- | Reflexive-transitive closure of direct named 'SurfaceStep'.
type SurfaceStepsTo sigEnv = Star (SurfaceStep sigEnv)

--------------------------------------------------------------------------------
-- Proof 3: Simulation (SurfaceStep -> RStepsTo -> Core StepsTo)
--------------------------------------------------------------------------------

-- | Simulation outcome relating a named surface target @e2@ to an erased runtime trace.
type SurfaceSimR :: SigEnv -> SExpr -> RTerm -> Type
data SurfaceSimR sigEnv e2 r1 where
    MkSurfaceSimR ::
        foreach (r2 :: RTerm) ->
        runtimeResolve sigEnv [] e2 :~: Just r2 ->
        RStepsTo r1 r2 ->
        SurfaceSimR sigEnv e2 r1

-- | Combined Surface-to-Core simulation outcome via 'reflectSteps'.
type SurfaceCoreSim :: SigEnv -> Sig -> SExpr -> Expr -> Type
data SurfaceCoreSim sigEnv sig se2 e1 where
    MkSurfaceCoreSim ::
        foreach (e2 :: Expr) (r2 :: RTerm) ->
        runtimeResolve sigEnv [] se2 :~: Just r2 ->
        StepsTo sig [] e1 e2 ->
        eraseTerm e2 :~: r2 ->
        SurfaceCoreSim sigEnv sig se2 e1

rStepsAppL :: RStepsTo f f' -> RStepsTo (RApp f e) (RApp f' e)
rStepsAppL StarRefl = StarRefl
rStepsAppL (StarStep st rest) = StarStep (RSAppL st) (rStepsAppL rest)

rStepsUnbox :: RStepsTo e e' -> RStepsTo (RUnbox e) (RUnbox e')
rStepsUnbox StarRefl = StarRefl
rStepsUnbox (StarStep st rest) = StarStep (RSUnboxCong st) (rStepsUnbox rest)

rStepsCoApp :: RStepsTo e e' -> RStepsTo (RCoApp e) (RCoApp e')
rStepsCoApp StarRefl = StarRefl
rStepsCoApp (StarStep st rest) = StarStep (RSCoAppCong st) (rStepsCoApp rest)

rStepsCaseScrut :: RStepsTo e e' -> RStepsTo (RCase e alts) (RCase e' alts)
rStepsCaseScrut StarRefl = StarRefl
rStepsCaseScrut (StarStep st rest) = StarStep (RSCaseScrut st) (rStepsCaseScrut rest)

rStepsCaseRScrut :: RStepsTo e e' -> RStepsTo (RCaseR e alts) (RCaseR e' alts)
rStepsCaseRScrut StarRefl = StarRefl
rStepsCaseRScrut (StarStep st rest) = StarStep (RSCaseRScrut st) (rStepsCaseRScrut rest)

rApplyOrdSteps ::
    foreach (tags :: List SlotTag) (alt1 :: RTerm) (alt2 :: RTerm) (es :: List RTerm) ->
    RStepsTo alt1 alt2 ->
    RStepsTo (rApplyOrd tags alt1 es) (rApplyOrd tags alt2 es)
rApplyOrdSteps [] _ _ _ st = st
rApplyOrdSteps (TagTy : tags) alt1 alt2 es st = rApplyOrdSteps tags (RUnbox alt1) (RUnbox alt2) es (rStepsUnbox st)
rApplyOrdSteps (TagTyK : tags) alt1 alt2 es st = rApplyOrdSteps tags (RUnbox alt1) (RUnbox alt2) es (rStepsUnbox st)
rApplyOrdSteps (TagTyArr : tags) alt1 alt2 es st = rApplyOrdSteps tags (RUnbox alt1) (RUnbox alt2) es (rStepsUnbox st)
rApplyOrdSteps (TagCo : tags) alt1 alt2 es st = rApplyOrdSteps tags (RCoApp alt1) (RCoApp alt2) es (rStepsCoApp st)
rApplyOrdSteps (TagPrim : _) _ _ [] st = st
rApplyOrdSteps (TagPrim : tags) alt1 alt2 (e : es) st =
    rApplyOrdSteps tags (RApp alt1 (RLam (shiftRTerm Zero e))) (RApp alt2 (RLam (shiftRTerm Zero e))) es (rStepsAppL st)
rApplyOrdSteps (TagTm : _) _ _ [] st = st
rApplyOrdSteps (TagTm : tags) alt1 alt2 (e : es) st =
    rApplyOrdSteps tags (RApp alt1 e) (RApp alt2 e) es (rStepsAppL st)

noPrimFieldsReady ::
    foreach (sigEnv :: SigEnv) (sc :: NameScope) (tags :: List SlotTag) (sargs :: List SConArg) (es :: List RTerm) ->
    NoPrimTags tags ->
    runtimeConArgs sigEnv sc tags sargs :~: Just es ->
    FieldsReady RLit tags es
noPrimFieldsReady _ _ [] [] _ NPTNil eq = case eq of Refl -> ReadyEnd
noPrimFieldsReady sigEnv sc (TagTy : tags) (SArgTy _ : args) es (NPTErased e np) eq =
    ReadyErased e (noPrimFieldsReady sigEnv sc tags args es np eq)
noPrimFieldsReady sigEnv sc (TagTyK : tags) (SArgTy _ : args) es (NPTErased e np) eq =
    ReadyErased e (noPrimFieldsReady sigEnv sc tags args es np eq)
noPrimFieldsReady sigEnv sc (TagTyArr : tags) (SArgTy _ : args) es (NPTErased e np) eq =
    ReadyErased e (noPrimFieldsReady sigEnv sc tags args es np eq)
noPrimFieldsReady sigEnv sc (TagCo : tags) (SArgCo _ : args) es (NPTErased e np) eq =
    ReadyErased e (noPrimFieldsReady sigEnv sc tags args es np eq)
noPrimFieldsReady sigEnv sc (TagCo : tags) (SArgRCo _ : args) es (NPTErased e np) eq =
    ReadyErased e (noPrimFieldsReady sigEnv sc tags args es np eq)
noPrimFieldsReady sigEnv sc (TagTm : tags) (SArgTm se : args) _ (NPTTm np) eq =
    case runtimeResolve sigEnv sc se of
        Nothing -> case eq of {}
        Just _ -> case runtimeConArgs sigEnv sc tags args of
            Nothing -> case eq of {}
            Just rs -> case eq of
                Refl -> ReadyLazy LazyTm (noPrimFieldsReady sigEnv sc tags args rs np Refl)
noPrimFieldsReady _ _ [] (_ : _) _ NPTNil eq = case eq of {}
noPrimFieldsReady _ _ (TagTy : _) [] _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTy : _) (SArgCo _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTy : _) (SArgRCo _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTy : _) (SArgTm _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTyK : _) [] _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTyK : _) (SArgCo _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTyK : _) (SArgRCo _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTyK : _) (SArgTm _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTyArr : _) [] _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTyArr : _) (SArgCo _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTyArr : _) (SArgRCo _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTyArr : _) (SArgTm _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagCo : _) [] _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagCo : _) (SArgTy _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagCo : _) (SArgTm _ : _) _ (NPTErased _ _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTm : _) [] _ (NPTTm _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTm : _) (SArgTy _ : _) _ (NPTTm _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTm : _) (SArgCo _ : _) _ (NPTTm _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTm : _) (SArgRCo _ : _) _ (NPTTm _) eq = case eq of {}
noPrimFieldsReady _ _ (TagTm : _) _ _ (NPTErased er _) _ = case er of {}
noPrimFieldsReady _ _ (TagPrim : _) _ _ (NPTErased er _) _ = case er of {}

vanillaNoPrim ::
    foreach (slots :: List Slot) (fts :: List VanillaField) ->
    extractVanillaFields slots :~: Just fts ->
    NoPrimTags (slotTagsOfSlots slots)
vanillaNoPrim [] _ _ = NPTNil
vanillaNoPrim (SField _ _ : slots) _ eq = case extractVanillaFields slots of
    Nothing -> case eq of {}
    Just rest -> NPTTm (vanillaNoPrim slots rest Refl)
vanillaNoPrim (SEx _ : _) _ eq = case eq of {}
vanillaNoPrim (SEq _ : _) _ eq = case eq of {}
vanillaNoPrim (SEqR _ : _) _ eq = case eq of {}
vanillaNoPrim (SSizeOrd _ _ _ _ : _) _ eq = case eq of {}
vanillaNoPrim (SPrimField _ : _) _ eq = case eq of {}

findConSpecLookup ::
    foreach (cname :: Name) (k :: Nat) (cnames :: List Name) (cs :: List Con) (j :: Nat) (slots :: List Slot) ->
    findConSpec cname k cnames cs :~: Just (MkConSpec j slots) ->
    LookupWithOff k cnames j cname
data LookupWithOff k cnames j cname where
    MkLookupWithOff :: foreach (rel :: Nat) -> addNatS k rel :~: j -> Lookup cnames rel cname -> LookupWithOff k cnames j cname

findConSpecLookup _ _ [] _ _ _ eq = case eq of {}
findConSpecLookup _ _ (_ : _) [] _ _ eq = case eq of {}
findConSpecLookup cname k (c : cnames) (MkCon _ : cs) j slots eq = case sameName cname c of
    True -> case sameNameTrue cname c Refl of
        Refl -> case eq of
            Refl -> case addNatZeroR k of Refl -> MkLookupWithOff Zero Refl LHere
    False -> case findConSpecLookup cname (Succ k) cnames cs j slots eq of
        MkLookupWithOff rel eqAdd lu -> case addNatSuccR k rel of
            Refl -> MkLookupWithOff (Succ rel) eqAdd (LThere lu)

orderRuntimeAltsLookup ::
    foreach (cnames :: List Name) (j :: Nat) (cname :: Name) (resolved :: List RuntimeAlt) (alts :: List RTerm) (altR :: RTerm) ->
    Lookup cnames j cname ->
    orderRuntimeAltsAcc cnames resolved :~: Just alts ->
    findRuntimeAlt cname resolved :~: Just altR ->
    Lookup alts j altR
orderRuntimeAltsLookup (cname : cnames) Zero _ resolved _ _ LHere eqOrd eqFind =
    case eqFind of
        Refl -> case orderRuntimeAltsAcc cnames resolved of
            Nothing -> case eqOrd of {}
            Just _ -> case eqOrd of Refl -> LHere
orderRuntimeAltsLookup (c : cnames) (Succ j) cname resolved _ altR (LThere lu) eqOrd eqFind =
    case findRuntimeAlt c resolved of
        Nothing -> case eqOrd of {}
        Just _ -> case orderRuntimeAltsAcc cnames resolved of
            Nothing -> case eqOrd of {}
            Just rest -> case eqOrd of Refl -> LThere (orderRuntimeAltsLookup cnames j cname resolved rest altR lu Refl eqFind)

notInSeenUnique ::
    foreach (nm :: Name) (seen :: List Name) (xs :: List RuntimeAlt) (r :: RTerm) ->
    memName nm seen :~: True ->
    checkUniqueRuntime seen xs :~: Just 'CheckOk ->
    findRuntimeAlt nm xs :~: Just r ->
    Void
notInSeenUnique _ _ [] _ _ _ eqF = case eqF of {}
notInSeenUnique nm seen (MkRuntimeAlt c _ : rest) r eqMem eqU eqF = case memName c seen of
    True -> case eqU of {}
    False -> case sameName nm c of
        True -> case sameNameTrue nm c Refl of
            Refl -> case eqMem of {}
        False -> notInSeenUnique nm (c : seen) rest r (memStepS nm c seen eqMem) eqU eqF
  where
    memStepS :: foreach (a :: Name) (b :: Name) (bs :: List Name) -> memName a bs :~: True -> memName a (b : bs) :~: True
    memStepS a b _ e = case sameName a b of
        True -> Refl
        False -> e

data FoundAltRuntime sigEnv cname slots binders body resolved where
    MkFoundAltRuntime ::
        foreach (bodySc :: NameScope) (bodyR :: RTerm) ->
        extendAltNameScope slots [] binders :~: Just bodySc ->
        runtimeResolve sigEnv bodySc body :~: Just bodyR ->
        findRuntimeAlt cname resolved :~: Just (wrapRuntimeAltBody slots bodyR) ->
        FoundAltRuntime sigEnv cname slots binders body resolved

findSAltInRuntime ::
    foreach (sigEnv :: SigEnv) (cnames :: List Name) (cs :: List Con) (salts :: List SAlt) (resolved :: List RuntimeAlt) (cname :: Name) (j :: Nat) (slots :: List Slot) (binders :: List Name) (body :: SExpr) (seen :: List Name) ->
    findConSpec cname Zero cnames cs :~: Just (MkConSpec j slots) ->
    FindSAlt cname salts binders body ->
    runtimeAlts sigEnv [] cnames cs salts :~: Just resolved ->
    checkUniqueRuntime seen resolved :~: Just 'CheckOk ->
    FoundAltRuntime sigEnv cname slots binders body resolved
findSAltInRuntime sigEnv cnames cs (SAlt cname binders body : rest) _ _ _ slots _ _ _ eqSpec FSAHere eqRA _ =
    case eqSpec of
        Refl -> case extendAltNameScope slots [] binders of
            Nothing -> case eqRA of {}
            Just bodySc -> case runtimeResolve sigEnv bodySc body of
                Nothing -> case eqRA of {}
                Just bodyR -> case runtimeAlts sigEnv [] cnames cs rest of
                    Nothing -> case eqRA of {}
                    Just _ -> case eqRA of
                        Refl -> case sameNameRefl cname of
                            Refl -> MkFoundAltRuntime bodySc bodyR Refl Refl Refl
findSAltInRuntime sigEnv cnames cs (SAlt other bs0 body0 : rest) _ cname j slots binders body seen eqSpec (FSAThere fs) eqRA eqU =
    case findConSpec other Zero cnames cs of
        Nothing -> case eqRA of {}
        Just (MkConSpec _ slots0) -> case extendAltNameScope slots0 [] bs0 of
            Nothing -> case eqRA of {}
            Just bodySc0 -> case runtimeResolve sigEnv bodySc0 body0 of
                Nothing -> case eqRA of {}
                Just _ -> case runtimeAlts sigEnv [] cnames cs rest of
                    Nothing -> case eqRA of {}
                    Just more -> case eqRA of
                        Refl -> case memName other seen of
                            True -> case eqU of {}
                            False -> case findSAltInRuntime sigEnv cnames cs rest more cname j slots binders body (other : seen) eqSpec fs Refl eqU of
                                MkFoundAltRuntime bodySc bodyR eqExt eqBody eqFind -> case sameName cname other of
                                    True -> case sameNameTrue cname other Refl of
                                        Refl -> case notInSeenUnique cname (cname : seen) more (wrapRuntimeAltBody slots bodyR) (case sameNameRefl cname of Refl -> Refl) eqU eqFind of {}
                                    False -> MkFoundAltRuntime bodySc bodyR eqExt eqBody eqFind

data FoundAltRRuntime sigEnv cname fts binders eqNm body resolved where
    MkFoundAltRRuntime ::
        foreach (bodySc :: NameScope) (bodyR :: RTerm) ->
        extendAltRNameScope fts [] binders eqNm :~: Just bodySc ->
        runtimeResolve sigEnv bodySc body :~: Just bodyR ->
        findRuntimeAlt cname resolved :~: Just (wrapRuntimeAltRBody fts bodyR) ->
        FoundAltRRuntime sigEnv cname fts binders eqNm body resolved

findSAltRInRuntime ::
    foreach (sigEnv :: SigEnv) (cnames :: List Name) (cs :: List Con) (salts :: List SAltR) (resolved :: List RuntimeAlt) (cname :: Name) (j :: Nat) (slots :: List Slot) (fts :: List VanillaField) (binders :: List Name) (eqNm :: Name) (body :: SExpr) (seen :: List Name) ->
    findConSpec cname Zero cnames cs :~: Just (MkConSpec j slots) ->
    extractVanillaFields slots :~: Just fts ->
    FindSAltR cname salts binders eqNm body ->
    runtimeAltRs sigEnv [] cnames cs salts :~: Just resolved ->
    checkUniqueRuntime seen resolved :~: Just 'CheckOk ->
    FoundAltRRuntime sigEnv cname fts binders eqNm body resolved
findSAltRInRuntime sigEnv cnames cs (SAltR cname binders eqNm body : rest) _ _ _ _ fts _ _ _ _ eqSpec eqVan FSARHere eqRA _ =
    case eqSpec of
        Refl -> case eqVan of
            Refl -> case extendAltRNameScope fts [] binders eqNm of
                Nothing -> case eqRA of {}
                Just bodySc -> case runtimeResolve sigEnv bodySc body of
                    Nothing -> case eqRA of {}
                    Just bodyR -> case runtimeAltRs sigEnv [] cnames cs rest of
                        Nothing -> case eqRA of {}
                        Just _ -> case eqRA of
                            Refl -> case sameNameRefl cname of
                                Refl -> MkFoundAltRRuntime bodySc bodyR Refl Refl Refl
findSAltRInRuntime sigEnv cnames cs (SAltR other bs0 eq0 body0 : rest) _ cname j slots fts binders eqNm body seen eqSpec eqVan (FSARThere fs) eqRA eqU =
    case findConSpec other Zero cnames cs of
        Nothing -> case eqRA of {}
        Just (MkConSpec _ slots0) -> case extractVanillaFields slots0 of
            Nothing -> case eqRA of {}
            Just fts0 -> case extendAltRNameScope fts0 [] bs0 eq0 of
                Nothing -> case eqRA of {}
                Just bodySc0 -> case runtimeResolve sigEnv bodySc0 body0 of
                    Nothing -> case eqRA of {}
                    Just _ -> case runtimeAltRs sigEnv [] cnames cs rest of
                        Nothing -> case eqRA of {}
                        Just more -> case eqRA of
                            Refl -> case memName other seen of
                                True -> case eqU of {}
                                False -> case findSAltRInRuntime sigEnv cnames cs rest more cname j slots fts binders eqNm body (other : seen) eqSpec eqVan fs Refl eqU of
                                    MkFoundAltRRuntime bodySc bodyR eqExt eqBody eqFind -> case sameName cname other of
                                        True -> case sameNameTrue cname other Refl of
                                            Refl -> case notInSeenUnique cname (cname : seen) more (wrapRuntimeAltRBody fts bodyR) (case sameNameRefl cname of Refl -> Refl) eqU eqFind of {}
                                        False -> MkFoundAltRRuntime bodySc bodyR eqExt eqBody eqFind

{- | Reduce @rApplyOrd (slotTagsOfSlots slots) (wrapRuntimeAltBody slots bodyR) es@
step-by-step to @runtimeResolve sigEnv [] (substConArgs binders args body)@.
-}
applyAltSlotsSim ::
    foreach (sigEnv :: SigEnv) (slots :: List Slot) (binders :: List Name) (args :: List SConArg) (es :: List RTerm) (body :: SExpr) (bodyR :: RTerm) ->
    NoPrimTags (slotTagsOfSlots slots) ->
    runtimeConArgs sigEnv [] (slotTagsOfSlots slots) args :~: Just es ->
    extendAltNameScope slots [] binders :~: Just (pushBinders binders []) ->
    runtimeResolve sigEnv (pushBinders binders []) body :~: Just bodyR ->
    SurfaceSimR sigEnv (substConArgs binders args body) (rApplyOrd (slotTagsOfSlots slots) (wrapRuntimeAltBody slots bodyR) es)
applyAltSlotsSim _ [] [] [] _ _ bodyR NPTNil eqArgs _ eqBody =
    case eqArgs of Refl -> MkSurfaceSimR bodyR eqBody StarRefl
applyAltSlotsSim sigEnv (SEx KType : slots) (b : bs) (SArgTy _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltExSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SEx (KUnboxed _) : slots) (b : bs) (SArgTy _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltExSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SEx (KTy _) : slots) (b : bs) (SArgTy _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltExSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SEx (KFun _ _ _) : slots) (b : bs) (SArgTy _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltExSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SEx (KCoFun _ _ _) : slots) (b : bs) (SArgTy _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltExSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SEq _ : slots) (b : bs) (SArgCo _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltCoSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SEq _ : slots) (b : bs) (SArgRCo _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltCoSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SEqR _ : slots) (b : bs) (SArgCo _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltCoSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SEqR _ : slots) (b : bs) (SArgRCo _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltCoSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SSizeOrd _ _ _ _ : slots) (b : bs) (SArgCo _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltCoSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SSizeOrd _ _ _ _ : slots) (b : bs) (SArgRCo _ : args) es body bodyR (NPTErased _ np) eqArgs eqExt eqBody =
    applyAltCoSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody
applyAltSlotsSim sigEnv (SField _ _ : slots) (b : bs) (SArgTm arg : args) _ body bodyR (NPTTm np) eqArgs eqExt eqBody =
    case inspect (runtimeResolve sigEnv []) arg of
        Reveal Nothing Refl -> case eqArgs of {}
        Reveal (Just argR) Refl -> case inspect (runtimeConArgs sigEnv [] (slotTagsOfSlots slots)) args of
            Reveal Nothing Refl -> case eqArgs of {}
            Reveal (Just es') Refl -> case eqArgs of
                Refl ->
                    let cl = runtimeResolveClosed sigEnv [] arg argR Refl
                        step1 = starSingle RSBeta
                        p = pushBinders bs []
                     in case pushBindersAppend bs [] (Just b : []) of
                            Refl -> case appendNameScopeNilR p of
                                Refl -> case extendAltLen slots [] bs p (extendAltTransfer slots (Just b : []) [] bs (appendNameScope p (Just b : [])) eqExt) of
                                    Refl -> case addNatZeroR (lenSlots slots) of
                                        Refl -> case substWrapAltBody slots Zero argR bodyR cl of
                                            Refl -> case memPushBinders b bs [] of
                                                eqMem ->
                                                    let eqBody' :: runtimeResolve sigEnv p (substUnder bs b arg body) :~: Just (substRTerm (lenNameScope p) argR bodyR)
                                                        eqBody' = case inspect (memName b) bs of
                                                            Reveal True Refl -> runtimeResolveShadowSubst sigEnv p (Just b) [] argR body bodyR (ShadowBound eqMem) cl eqBody
                                                            Reveal False Refl -> runtimeResolveSubst sigEnv p b [] arg argR body bodyR eqMem Refl cl eqBody
                                                        rStep = rApplyOrdSteps (slotTagsOfSlots slots) (RApp (RLam (wrapRuntimeAltBody slots bodyR)) argR) (wrapRuntimeAltBody slots (substRTerm (lenNameScope p) argR bodyR)) es' step1
                                                     in case applyAltSlotsSim sigEnv slots bs args es' (substUnder bs b arg body) (substRTerm (lenNameScope p) argR bodyR) np Refl (extendAltTransfer slots (Just b : []) [] bs (appendNameScope p (Just b : [])) eqExt) eqBody' of
                                                            MkSurfaceSimR rEnd eqEnd restSteps ->
                                                                MkSurfaceSimR rEnd eqEnd (starTrans rStep restSteps)
applyAltSlotsSim _ (SField _ _ : _) (_ : _) (SArgTm _ : _) _ _ _ (NPTErased er _) _ _ _ = case er of {}
applyAltSlotsSim _ (SPrimField _ : _) _ _ _ _ _ (NPTErased er _) _ _ _ = case er of {}
applyAltSlotsSim _ [] [] (_ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ [] (_ : _) _ _ _ _ _ _ eqExt _ = case eqExt of {}
applyAltSlotsSim _ (_ : _) [] _ _ _ _ _ _ eqExt _ = case eqExt of {}
applyAltSlotsSim _ (SEx k : _) (_ : _) [] _ _ _ _ eqArgs _ _ = case k of KType -> case eqArgs of {}; KUnboxed _ -> case eqArgs of {}; KTy _ -> case eqArgs of {}; KFun _ _ _ -> case eqArgs of {}; KCoFun _ _ _ -> case eqArgs of {}
applyAltSlotsSim _ (SEx k : _) (_ : _) (SArgCo _ : _) _ _ _ _ eqArgs _ _ = case k of KType -> case eqArgs of {}; KUnboxed _ -> case eqArgs of {}; KTy _ -> case eqArgs of {}; KFun _ _ _ -> case eqArgs of {}; KCoFun _ _ _ -> case eqArgs of {}
applyAltSlotsSim _ (SEx k : _) (_ : _) (SArgRCo _ : _) _ _ _ _ eqArgs _ _ = case k of KType -> case eqArgs of {}; KUnboxed _ -> case eqArgs of {}; KTy _ -> case eqArgs of {}; KFun _ _ _ -> case eqArgs of {}; KCoFun _ _ _ -> case eqArgs of {}
applyAltSlotsSim _ (SEx k : _) (_ : _) (SArgTm _ : _) _ _ _ _ eqArgs _ _ = case k of KType -> case eqArgs of {}; KUnboxed _ -> case eqArgs of {}; KTy _ -> case eqArgs of {}; KFun _ _ _ -> case eqArgs of {}; KCoFun _ _ _ -> case eqArgs of {}
applyAltSlotsSim _ (SEq _ : _) (_ : _) [] _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SEq _ : _) (_ : _) (SArgTy _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SEq _ : _) (_ : _) (SArgTm _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SEqR _ : _) (_ : _) [] _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SEqR _ : _) (_ : _) (SArgTy _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SEqR _ : _) (_ : _) (SArgTm _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SSizeOrd _ _ _ _ : _) (_ : _) [] _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SSizeOrd _ _ _ _ : _) (_ : _) (SArgTy _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SSizeOrd _ _ _ _ : _) (_ : _) (SArgTm _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SField _ _ : _) (_ : _) [] _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SField _ _ : _) (_ : _) (SArgTy _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SField _ _ : _) (_ : _) (SArgCo _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltSlotsSim _ (SField _ _ : _) (_ : _) (SArgRCo _ : _) _ _ _ _ eqArgs _ _ = case eqArgs of {}

applyAltExSlotSim ::
    foreach (sigEnv :: SigEnv) (slots :: List Slot) (b :: Name) (bs :: List Name) (args :: List SConArg) (es :: List RTerm) (body :: SExpr) (bodyR :: RTerm) ->
    NoPrimTags (slotTagsOfSlots slots) ->
    runtimeConArgs sigEnv [] (slotTagsOfSlots slots) args :~: Just es ->
    extendAltNameScope slots (Just b : []) bs :~: Just (pushBinders bs (Just b : [])) ->
    runtimeResolve sigEnv (pushBinders bs (Just b : [])) body :~: Just bodyR ->
    SurfaceSimR sigEnv (substConArgs bs args (substUnder bs b (SEAbsurd STMatchability (SCoRefl STMatchability)) body)) (rApplyOrd (slotTagsOfSlots slots) (RUnbox (RBox (wrapRuntimeAltBody slots bodyR))) es)
applyAltExSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody =
    let step1 = starSingle RSUnbox
        p = pushBinders bs []
     in case pushBindersAppend bs [] (Just b : []) of
            Refl -> case appendNameScopeNilR p of
                Refl -> case extendAltLen slots [] bs p (extendAltTransfer slots (Just b : []) [] bs (appendNameScope p (Just b : [])) eqExt) of
                    Refl -> case addNatZeroR (lenSlots slots) of
                        Refl -> case substWrapAltBody slots Zero RAbsurd bodyR CRAbsurd of
                            Refl -> case memPushBinders b bs [] of
                                eqMem ->
                                    let eqBody' :: runtimeResolve sigEnv p (substUnder bs b (SEAbsurd STMatchability (SCoRefl STMatchability)) body) :~: Just (substRTerm (lenNameScope p) RAbsurd bodyR)
                                        eqBody' = case inspect (memName b) bs of
                                            Reveal True Refl -> runtimeResolveShadowSubst sigEnv p (Just b) [] RAbsurd body bodyR (ShadowBound eqMem) CRAbsurd eqBody
                                            Reveal False Refl -> runtimeResolveSubst sigEnv p b [] (SEAbsurd STMatchability (SCoRefl STMatchability)) RAbsurd body bodyR eqMem Refl CRAbsurd eqBody
                                        rStep = rApplyOrdSteps (slotTagsOfSlots slots) (RUnbox (RBox (wrapRuntimeAltBody slots bodyR))) (wrapRuntimeAltBody slots (substRTerm (lenNameScope p) RAbsurd bodyR)) es step1
                                     in case applyAltSlotsSim sigEnv slots bs args es (substUnder bs b (SEAbsurd STMatchability (SCoRefl STMatchability)) body) (substRTerm (lenNameScope p) RAbsurd bodyR) np eqArgs (extendAltTransfer slots (Just b : []) [] bs (appendNameScope p (Just b : [])) eqExt) eqBody' of
                                            MkSurfaceSimR rEnd eqEnd restSteps ->
                                                MkSurfaceSimR rEnd eqEnd (starTrans rStep restSteps)

applyAltCoSlotSim ::
    foreach (sigEnv :: SigEnv) (slots :: List Slot) (b :: Name) (bs :: List Name) (args :: List SConArg) (es :: List RTerm) (body :: SExpr) (bodyR :: RTerm) ->
    NoPrimTags (slotTagsOfSlots slots) ->
    runtimeConArgs sigEnv [] (slotTagsOfSlots slots) args :~: Just es ->
    extendAltNameScope slots (Just b : []) bs :~: Just (pushBinders bs (Just b : [])) ->
    runtimeResolve sigEnv (pushBinders bs (Just b : [])) body :~: Just bodyR ->
    SurfaceSimR sigEnv (substConArgs bs args (substUnder bs b (SEAbsurd STMatchability (SCoRefl STMatchability)) body)) (rApplyOrd (slotTagsOfSlots slots) (RCoApp (RCoLam (wrapRuntimeAltBody slots bodyR))) es)
applyAltCoSlotSim sigEnv slots b bs args es body bodyR np eqArgs eqExt eqBody =
    let step1 = starSingle RSCoBeta
        p = pushBinders bs []
     in case pushBindersAppend bs [] (Just b : []) of
            Refl -> case appendNameScopeNilR p of
                Refl -> case extendAltLen slots [] bs p (extendAltTransfer slots (Just b : []) [] bs (appendNameScope p (Just b : [])) eqExt) of
                    Refl -> case addNatZeroR (lenSlots slots) of
                        Refl -> case substWrapAltBody slots Zero RAbsurd bodyR CRAbsurd of
                            Refl -> case memPushBinders b bs [] of
                                eqMem ->
                                    let eqBody' :: runtimeResolve sigEnv p (substUnder bs b (SEAbsurd STMatchability (SCoRefl STMatchability)) body) :~: Just (substRTerm (lenNameScope p) RAbsurd bodyR)
                                        eqBody' = case inspect (memName b) bs of
                                            Reveal True Refl -> runtimeResolveShadowSubst sigEnv p (Just b) [] RAbsurd body bodyR (ShadowBound eqMem) CRAbsurd eqBody
                                            Reveal False Refl -> runtimeResolveSubst sigEnv p b [] (SEAbsurd STMatchability (SCoRefl STMatchability)) RAbsurd body bodyR eqMem Refl CRAbsurd eqBody
                                        rStep = rApplyOrdSteps (slotTagsOfSlots slots) (RCoApp (RCoLam (wrapRuntimeAltBody slots bodyR))) (wrapRuntimeAltBody slots (substRTerm (lenNameScope p) RAbsurd bodyR)) es step1
                                     in case applyAltSlotsSim sigEnv slots bs args es (substUnder bs b (SEAbsurd STMatchability (SCoRefl STMatchability)) body) (substRTerm (lenNameScope p) RAbsurd bodyR) np eqArgs (extendAltTransfer slots (Just b : []) [] bs (appendNameScope p (Just b : [])) eqExt) eqBody' of
                                            MkSurfaceSimR rEnd eqEnd restSteps ->
                                                MkSurfaceSimR rEnd eqEnd (starTrans rStep restSteps)

-- | Reduce @RCoApp (rApplyOrd (slotTagsOfSlots slots) (wrapRuntimeAltRBody fts bodyR) es)@ for 'SSCaseR'.
applyAltRFieldsSim ::
    foreach (sigEnv :: SigEnv) (slots :: List Slot) (fts :: List VanillaField) (binders :: List Name) (args :: List SConArg) (es :: List RTerm) (eqNm :: Name) (body :: SExpr) (bodyR :: RTerm) ->
    extractVanillaFields slots :~: Just fts ->
    runtimeConArgs sigEnv [] (slotTagsOfSlots slots) args :~: Just es ->
    extendAltRNameScope fts [] binders eqNm :~: Just (Just eqNm : pushBinders binders []) ->
    runtimeResolve sigEnv (Just eqNm : pushBinders binders []) body :~: Just bodyR ->
    SurfaceSimR sigEnv (substSExpr eqNm (SEAbsurd STMatchability (SCoRefl STMatchability)) (substConArgsUnder (eqNm : []) binders args body)) (RCoApp (rApplyOrd (slotTagsOfSlots slots) (wrapRuntimeAltRBody fts bodyR) es))
applyAltRFieldsSim sigEnv [] [] [] [] _ eqNm body bodyR _ eqArgs _ eqBody =
    case eqArgs of
        Refl ->
            case runtimeResolveSubst sigEnv [] eqNm [] (SEAbsurd STMatchability (SCoRefl STMatchability)) RAbsurd body bodyR Refl Refl CRAbsurd eqBody of
                eqFinal -> MkSurfaceSimR (substRTerm Zero RAbsurd bodyR) eqFinal (starSingle RSCoBeta)
applyAltRFieldsSim sigEnv (SField _ _ : slots) (_ : fts) (b : bs) (SArgTm arg : args) _ eqNm body bodyR eqVan eqArgs eqExt eqBody =
    case inspect extractVanillaFields slots of
        Reveal Nothing Refl -> case eqVan of {}
        Reveal (Just fts') Refl -> case eqVan of
            Refl -> case inspect (runtimeResolve sigEnv []) arg of
                Reveal Nothing Refl -> case eqArgs of {}
                Reveal (Just argR) Refl -> case inspect (runtimeConArgs sigEnv [] (slotTagsOfSlots slots)) args of
                    Reveal Nothing Refl -> case eqArgs of {}
                    Reveal (Just es') Refl -> case eqArgs of
                        Refl ->
                            let cl = runtimeResolveClosed sigEnv [] arg argR Refl
                                step1 = starSingle RSBeta
                                p = pushBinders bs []
                             in case pushBindersAppend bs [] (Just b : []) of
                                    Refl -> case appendNameScopeNilR p of
                                        Refl -> case extendAltRLen fts' [] bs eqNm (Just eqNm : p) (extendAltRTransfer fts' (Just b : []) [] bs eqNm (Just eqNm : appendNameScope p (Just b : [])) eqExt) of
                                            Refl -> case addNatZeroR (lenVanillaFields fts') of
                                                Refl -> case substWrapAltRBody fts' Zero argR bodyR cl of
                                                    Refl -> case memPushBinders b bs [] of
                                                        eqMem ->
                                                            let eqBody' :: runtimeResolve sigEnv (Just eqNm : p) (substUnder (eqNm : bs) b arg body) :~: Just (substRTerm (Succ (lenNameScope p)) argR bodyR)
                                                                eqBody' = case inspect (sameName b) eqNm of
                                                                    Reveal True Refl ->
                                                                        runtimeResolveShadowSubst
                                                                            sigEnv
                                                                            (Just eqNm : p)
                                                                            (Just b)
                                                                            []
                                                                            argR
                                                                            body
                                                                            bodyR
                                                                            (ShadowBound Refl)
                                                                            cl
                                                                            eqBody
                                                                    Reveal False Refl -> case inspect (memName b) bs of
                                                                        Reveal True Refl ->
                                                                            runtimeResolveShadowSubst
                                                                                sigEnv
                                                                                (Just eqNm : p)
                                                                                (Just b)
                                                                                []
                                                                                argR
                                                                                body
                                                                                bodyR
                                                                                (shadowStep (Just b) (Just eqNm) p (ShadowBound eqMem))
                                                                                cl
                                                                                eqBody
                                                                        Reveal False Refl ->
                                                                            runtimeResolveSubst
                                                                                sigEnv
                                                                                (Just eqNm : p)
                                                                                b
                                                                                []
                                                                                arg
                                                                                argR
                                                                                body
                                                                                bodyR
                                                                                eqMem
                                                                                Refl
                                                                                cl
                                                                                eqBody
                                                                rStep = rStepsCoApp (rApplyOrdSteps (slotTagsOfSlots slots) (RApp (RLam (wrapRuntimeAltRBody fts' bodyR)) argR) (wrapRuntimeAltRBody fts' (substRTerm (Succ (lenNameScope p)) argR bodyR)) es' step1)
                                                             in case applyAltRFieldsSim sigEnv slots fts' bs args es' eqNm (substUnder (eqNm : bs) b arg body) (substRTerm (Succ (lenNameScope p)) argR bodyR) Refl Refl (extendAltRTransfer fts' (Just b : []) [] bs eqNm (Just eqNm : appendNameScope p (Just b : [])) eqExt) eqBody' of
                                                                    MkSurfaceSimR rEnd eqEnd restSteps ->
                                                                        MkSurfaceSimR rEnd eqEnd (starTrans rStep restSteps)
applyAltRFieldsSim _ [] (_ : _) _ _ _ _ _ _ eqVan _ _ _ = case eqVan of {}
applyAltRFieldsSim _ (SField _ _ : slots) [] _ _ _ _ _ _ eqVan _ _ _ = case extractVanillaFields slots of
    Nothing -> case eqVan of {}
    Just _ -> case eqVan of {}
applyAltRFieldsSim _ (SEx _ : _) _ _ _ _ _ _ _ eqVan _ _ _ = case eqVan of {}
applyAltRFieldsSim _ (SEq _ : _) _ _ _ _ _ _ _ eqVan _ _ _ = case eqVan of {}
applyAltRFieldsSim _ (SEqR _ : _) _ _ _ _ _ _ _ eqVan _ _ _ = case eqVan of {}
applyAltRFieldsSim _ (SSizeOrd _ _ _ _ : _) _ _ _ _ _ _ _ eqVan _ _ _ = case eqVan of {}
applyAltRFieldsSim _ (SPrimField _ : _) _ _ _ _ _ _ _ eqVan _ _ _ = case eqVan of {}
applyAltRFieldsSim _ [] [] (_ : _) _ _ _ _ _ _ _ eqExt _ = case eqExt of {}
applyAltRFieldsSim _ [] [] [] (_ : _) _ _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltRFieldsSim _ (SField _ _ : _) (_ : _) [] _ _ _ _ _ _ _ eqExt _ = case eqExt of {}
applyAltRFieldsSim _ (SField _ _ : _) (_ : _) (_ : _) [] _ _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltRFieldsSim _ (SField _ _ : _) (_ : _) (_ : _) (SArgTy _ : _) _ _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltRFieldsSim _ (SField _ _ : _) (_ : _) (_ : _) (SArgCo _ : _) _ _ _ _ _ eqArgs _ _ = case eqArgs of {}
applyAltRFieldsSim _ (SField _ _ : _) (_ : _) (_ : _) (SArgRCo _ : _) _ _ _ _ _ eqArgs _ _ = case eqArgs of {}

data ExtractedSAlt binders body where
    MkExtractedSAlt :: foreach (bs :: List Name) (b :: SExpr) -> bs :~: binders -> b :~: body -> ExtractedSAlt binders body

extractSAlt :: foreach (alts :: List SAlt) -> FindSAlt cname alts binders body -> ExtractedSAlt binders body
extractSAlt (SAlt _ bs b : _) FSAHere = MkExtractedSAlt bs b Refl Refl
extractSAlt (_ : rest) (FSAThere fs) = extractSAlt rest fs

data ExtractedSAltR binders eqNm body where
    MkExtractedSAltR :: foreach (bs :: List Name) (en :: Name) (b :: SExpr) -> bs :~: binders -> en :~: eqNm -> b :~: body -> ExtractedSAltR binders eqNm body

extractSAltR :: foreach (alts :: List SAltR) -> FindSAltR cname alts binders eqNm body -> ExtractedSAltR binders eqNm body
extractSAltR (SAltR _ bs en b : _) FSARHere = MkExtractedSAltR bs en b Refl Refl Refl
extractSAltR (_ : rest) (FSARThere fs) = extractSAltR rest fs

-- | Single-step simulation: every direct named 'SurfaceStep' simulates as zero or more 'RStep's.
surfaceStepToRSteps ::
    foreach (sigEnv :: SigEnv) (e1 :: SExpr) (e2 :: SExpr) (r1 :: RTerm) ->
    runtimeResolve sigEnv [] e1 :~: Just r1 ->
    SurfaceStep sigEnv e1 e2 ->
    SurfaceSimR sigEnv e2 r1
surfaceStepToRSteps sigEnv (SEApp (SELam _ x _ b) arg) _ _ eq SSBeta =
    case runtimeResolve sigEnv (Just x : []) b of
        Nothing -> case eq of {}
        Just bR -> case runtimeResolve sigEnv [] arg of
            Nothing -> case eq of {}
            Just argR -> case eq of
                Refl ->
                    let cl = runtimeResolveClosed sigEnv [] arg argR Refl
                        eqSub = runtimeResolveSubst sigEnv [] x [] arg argR b bR Refl Refl cl Refl
                     in MkSurfaceSimR (substRTerm Zero argR bR) eqSub (starSingle RSBeta)
surfaceStepToRSteps sigEnv (SEApp (SELamR _ _ x _ b) arg) _ _ eq SSBetaR =
    case runtimeResolve sigEnv (Just x : []) b of
        Nothing -> case eq of {}
        Just bR -> case runtimeResolve sigEnv [] arg of
            Nothing -> case eq of {}
            Just argR -> case eq of
                Refl ->
                    let cl = runtimeResolveClosed sigEnv [] arg argR Refl
                        eqSub = runtimeResolveSubst sigEnv [] x [] arg argR b bR Refl Refl cl Refl
                     in MkSurfaceSimR (substRTerm Zero argR bR) eqSub (starSingle RSBeta)
surfaceStepToRSteps sigEnv (SETApp (SETLam a _ b) _) _ _ eq SSTBeta =
    case runtimeResolve sigEnv (Just a : []) b of
        Nothing -> case eq of {}
        Just bR -> case eq of
            Refl ->
                let eqSub = runtimeResolveSubst sigEnv [] a [] (SEAbsurd STMatchability (SCoRefl STMatchability)) RAbsurd b bR Refl Refl CRAbsurd Refl
                 in MkSurfaceSimR (substRTerm Zero RAbsurd bR) eqSub (starSingle RSUnbox)
surfaceStepToRSteps sigEnv (SECoApp (SECoLam mnm _ _ b) _) _ _ eq SSCoBeta =
    case runtimeResolve sigEnv (mnm : []) b of
        Nothing -> case eq of {}
        Just bR -> case eq of
            Refl -> case mnm of
                Nothing ->
                    let eqSub = runtimeResolveShadowSubst sigEnv [] Nothing [] RAbsurd b bR ShadowAnon CRAbsurd Refl
                     in MkSurfaceSimR (substRTerm Zero RAbsurd bR) eqSub (starSingle RSCoBeta)
                Just c ->
                    let eqSub = runtimeResolveSubst sigEnv [] c [] (SEAbsurd STMatchability (SCoRefl STMatchability)) RAbsurd b bR Refl Refl CRAbsurd Refl
                     in MkSurfaceSimR (substRTerm Zero RAbsurd bR) eqSub (starSingle RSCoBeta)
surfaceStepToRSteps sigEnv (SECoAppR (SECoLamR mnm _ _ b) _) _ _ eq SSCoBetaR =
    case runtimeResolve sigEnv (mnm : []) b of
        Nothing -> case eq of {}
        Just bR -> case eq of
            Refl -> case mnm of
                Nothing ->
                    let eqSub = runtimeResolveShadowSubst sigEnv [] Nothing [] RAbsurd b bR ShadowAnon CRAbsurd Refl
                     in MkSurfaceSimR (substRTerm Zero RAbsurd bR) eqSub (starSingle RSCoBeta)
                Just c ->
                    let eqSub = runtimeResolveSubst sigEnv [] c [] (SEAbsurd STMatchability (SCoRefl STMatchability)) RAbsurd b bR Refl Refl CRAbsurd Refl
                     in MkSurfaceSimR (substRTerm Zero RAbsurd bR) eqSub (starSingle RSCoBeta)
surfaceStepToRSteps _ (SECast _ _) _ r1 eq SSCast = MkSurfaceSimR r1 eq StarRefl
surfaceStepToRSteps _ (SECastR _ _) _ r1 eq SSCastR = MkSurfaceSimR r1 eq StarRefl
surfaceStepToRSteps _ (SESubMult _ _) _ r1 eq SSSubMult = MkSurfaceSimR r1 eq StarRefl
surfaceStepToRSteps _ (SENewWrap _ _ _) _ r1 eq SSNewWrap = MkSurfaceSimR r1 eq StarRefl
surfaceStepToRSteps _ (SENewUnwrap _ _ _) _ r1 eq SSNewUnwrap = MkSurfaceSimR r1 eq StarRefl
surfaceStepToRSteps _ (SEPack _ _ _) _ r1 eq SSPack = MkSurfaceSimR r1 eq StarRefl
surfaceStepToRSteps sigEnv (SEUnpack _ wnm xnm _ sp _ sbody) _ _ eq SSUnpack =
    case runtimeResolve sigEnv [] sp of
        Nothing -> case eq of {}
        Just pR -> case runtimeResolve sigEnv (Just xnm : Just wnm : []) sbody of
            Nothing -> case eq of {}
            Just bodyR -> case eq of
                Refl ->
                    let eqInner :: runtimeResolve sigEnv (Just xnm : []) (substUnder (xnm : []) wnm (SEAbsurd STMatchability (SCoRefl STMatchability)) sbody) :~: Just (substRTerm (Succ Zero) RAbsurd bodyR)
                        eqInner = case sameName wnm xnm of
                            True -> runtimeResolveShadowSubst sigEnv (Just xnm : []) (Just wnm) [] RAbsurd sbody bodyR (ShadowBound Refl) CRAbsurd Refl
                            False -> runtimeResolveSubst sigEnv (Just xnm : []) wnm [] (SEAbsurd STMatchability (SCoRefl STMatchability)) RAbsurd sbody bodyR Refl Refl CRAbsurd Refl
                     in case eqInner of
                            Refl -> MkSurfaceSimR (RLet pR (substRTerm (Succ Zero) RAbsurd bodyR)) Refl StarRefl
surfaceStepToRSteps sigEnv (SELet _ x _ e1 e2) _ _ eq SSLet =
    case runtimeResolve sigEnv [] e1 of
        Nothing -> case eq of {}
        Just e1R -> case runtimeResolve sigEnv (Just x : []) e2 of
            Nothing -> case eq of {}
            Just e2R -> case eq of
                Refl ->
                    let cl = runtimeResolveClosed sigEnv [] e1 e1R Refl
                        eqSub = runtimeResolveSubst sigEnv [] x [] e1 e1R e2 e2R Refl Refl cl Refl
                     in MkSurfaceSimR (substRTerm Zero e1R e2R) eqSub (starSingle RSLet)
surfaceStepToRSteps sigEnv (SEFix x a b) _ _ eq SSFix =
    case runtimeResolve sigEnv (Just x : []) b of
        Nothing -> case eq of {}
        Just bR -> case eq of
            Refl ->
                let cl = runtimeResolveClosed sigEnv [] (SEFix x a b) (RFix bR) eq
                    eqSub = runtimeResolveSubst sigEnv [] x [] (SEFix x a b) (RFix bR) b bR Refl eq cl Refl
                 in MkSurfaceSimR (substRTerm Zero (RFix bR) bR) eqSub (starSingle RSFix)
surfaceStepToRSteps sigEnv (SECase _ (SECon cname _ args) scrutTy _ salts) _ _ eq (SSCase _ _ eqHead eqCon eqDecl eqType eqSpec eqTags np findAlt) =
    case inspect (lookupConMeta cname) (rawCons (sigEnvRaw sigEnv)) of
        Reveal Nothing Refl -> case eqCon of {}
        Reveal (Just (MkConMeta _ _ _ True _)) Refl -> case eqCon of {}
        Reveal (Just (MkConMeta _ d j False _)) Refl -> case eqCon of
            Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) scrutTy of
                Reveal Nothing Refl -> case eqHead of {}
                Reveal (Just _) Refl -> case eqHead of
                    Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                        Reveal Nothing Refl -> case eqDecl of {}
                        Reveal (Just (MkNewDecl _ _)) Refl -> case eqDecl of {}
                        Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eqDecl of {}
                        Reveal (Just (MkCoDecl _ _)) Refl -> case eqDecl of {}
                        Reveal (Just (MkDecl _ cs)) Refl -> case eqDecl of
                            Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                                Reveal Nothing Refl -> case eqType of {}
                                Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eqType of {}
                                Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eqType of {}
                                Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case eqType of
                                    Refl -> case inspect (findConSpec cname Zero cnames) cs of
                                        Reveal Nothing Refl -> case eqSpec of {}
                                        Reveal (Just (MkConSpec _ slots)) Refl -> case eqSpec of
                                            Refl -> case eqTags of
                                                Refl -> case extractSAlt salts findAlt of
                                                    MkExtractedSAlt binders body Refl Refl -> case inspect (runtimeConArgs sigEnv [] (slotTagsOfSlots slots)) args of
                                                        Reveal Nothing Refl -> case eq of {}
                                                        Reveal (Just es) Refl -> case inspect (runtimeAlts sigEnv [] cnames cs) salts of
                                                            Reveal Nothing Refl -> case eq of {}
                                                            Reveal (Just resolved) Refl -> case inspect (checkUniqueRuntime []) resolved of
                                                                Reveal Nothing Refl -> case eq of {}
                                                                Reveal (Just CheckOk) Refl -> case inspect (orderRuntimeAltsAcc cnames) resolved of
                                                                    Reveal Nothing Refl -> case eq of {}
                                                                    Reveal (Just alts) Refl -> case eq of
                                                                        Refl -> case findSAltInRuntime sigEnv cnames cs salts resolved cname j slots binders body [] Refl findAlt Refl Refl of
                                                                            MkFoundAltRuntime bodySc bodyR eqExt eqBody eqFind ->
                                                                                case findConSpecLookup cname Zero cnames cs j slots Refl of
                                                                                    MkLookupWithOff _ Refl luCname ->
                                                                                        let luAlt = orderRuntimeAltsLookup cnames j cname resolved alts (wrapRuntimeAltBody slots bodyR) luCname Refl eqFind
                                                                                            ready = noPrimFieldsReady sigEnv [] (slotTagsOfSlots slots) args es np Refl
                                                                                         in case extendAltPush slots [] binders bodySc eqExt of
                                                                                                Refl -> case applyAltSlotsSim sigEnv slots binders args es body bodyR np Refl eqExt eqBody of
                                                                                                    MkSurfaceSimR rEnd eqEnd restSteps ->
                                                                                                        MkSurfaceSimR rEnd eqEnd (starTrans (starSingle (RSCase ready luAlt)) restSteps)
surfaceStepToRSteps sigEnv (SECaseR _ (SECon cname _ args) scrutTy _ salts) _ _ eq (SSCaseR _ _ eqHead eqCon eqDecl eqType eqSpec eqVan eqTags findAlt) =
    case inspect (lookupConMeta cname) (rawCons (sigEnvRaw sigEnv)) of
        Reveal Nothing Refl -> case eqCon of {}
        Reveal (Just (MkConMeta _ _ _ True _)) Refl -> case eqCon of {}
        Reveal (Just (MkConMeta _ d j False _)) Refl -> case eqCon of
            Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) scrutTy of
                Reveal Nothing Refl -> case eqHead of {}
                Reveal (Just _) Refl -> case eqHead of
                    Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                        Reveal Nothing Refl -> case eqDecl of {}
                        Reveal (Just (MkNewDecl _ _)) Refl -> case eqDecl of {}
                        Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eqDecl of {}
                        Reveal (Just (MkCoDecl _ _)) Refl -> case eqDecl of {}
                        Reveal (Just (MkDecl _ cs)) Refl -> case eqDecl of
                            Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                                Reveal Nothing Refl -> case eqType of {}
                                Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eqType of {}
                                Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eqType of {}
                                Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case eqType of
                                    Refl -> case inspect (findConSpec cname Zero cnames) cs of
                                        Reveal Nothing Refl -> case eqSpec of {}
                                        Reveal (Just (MkConSpec _ slots)) Refl -> case eqSpec of
                                            Refl -> case inspect extractVanillaFields slots of
                                                Reveal Nothing Refl -> case eqVan of {}
                                                Reveal (Just fts) Refl -> case eqVan of
                                                    Refl -> case eqTags of
                                                        Refl -> case extractSAltR salts findAlt of
                                                            MkExtractedSAltR binders eqNm body Refl Refl Refl -> case inspect (runtimeConArgs sigEnv [] (slotTagsOfSlots slots)) args of
                                                                Reveal Nothing Refl -> case eq of {}
                                                                Reveal (Just es) Refl -> case inspect (runtimeAltRs sigEnv [] cnames cs) salts of
                                                                    Reveal Nothing Refl -> case eq of {}
                                                                    Reveal (Just resolved) Refl -> case inspect (checkUniqueRuntime []) resolved of
                                                                        Reveal Nothing Refl -> case eq of {}
                                                                        Reveal (Just CheckOk) Refl -> case inspect (orderRuntimeAltsAcc cnames) resolved of
                                                                            Reveal Nothing Refl -> case eq of {}
                                                                            Reveal (Just alts) Refl -> case eq of
                                                                                Refl -> case findSAltRInRuntime sigEnv cnames cs salts resolved cname j slots fts binders eqNm body [] Refl Refl findAlt Refl Refl of
                                                                                    MkFoundAltRRuntime bodySc bodyR eqExt eqBody eqFind ->
                                                                                        case findConSpecLookup cname Zero cnames cs j slots Refl of
                                                                                            MkLookupWithOff _ Refl luCname ->
                                                                                                let luAlt = orderRuntimeAltsLookup cnames j cname resolved alts (wrapRuntimeAltRBody fts bodyR) luCname Refl eqFind
                                                                                                    ready = noPrimFieldsReady sigEnv [] (slotTagsOfSlots slots) args es (vanillaNoPrim slots fts Refl) Refl
                                                                                                 in case extendAltRPush fts [] binders eqNm bodySc eqExt of
                                                                                                        Refl -> case applyAltRFieldsSim sigEnv slots fts binders args es eqNm body bodyR Refl Refl eqExt eqBody of
                                                                                                            MkSurfaceSimR rEnd eqEnd restSteps ->
                                                                                                                MkSurfaceSimR rEnd eqEnd (starTrans (starSingle (RSCaseR ready luAlt)) restSteps)
surfaceStepToRSteps sigEnv (SECaseSolo (SESolo field) arm) _ _ eq SSCaseSolo =
    case runtimeResolve sigEnv [] field of
        Nothing -> case eq of {}
        Just fieldR -> case runtimeResolve sigEnv [] arm of
            Nothing -> case eq of {}
            Just armR -> case eq of
                Refl -> case substShiftRTerm Zero armR fieldR of
                    Refl -> MkSurfaceSimR (RApp armR fieldR) Refl (starSingle RSBeta)
surfaceStepToRSteps sigEnv (SECaseSolo f a) (SECaseSolo f' _) _ eq (SSCaseSoloScrut st) =
    case runtimeResolve sigEnv [] f of
        Nothing -> case eq of {}
        Just fR -> case runtimeResolve sigEnv [] a of
            Nothing -> case eq of {}
            Just aR -> case eq of
                Refl -> case surfaceStepToRSteps sigEnv f f' fR Refl st of
                    MkSurfaceSimR fR' eqF' rSteps ->
                        case eqF' of Refl -> MkSurfaceSimR (RApp fR' aR) Refl (rStepsAppL rSteps)
surfaceStepToRSteps sigEnv (SEApp f a) (SEApp f' _) _ eq (SSAppL st) =
    case runtimeResolve sigEnv [] f of
        Nothing -> case eq of {}
        Just fR -> case runtimeResolve sigEnv [] a of
            Nothing -> case eq of {}
            Just aR -> case eq of
                Refl -> case surfaceStepToRSteps sigEnv f f' fR Refl st of
                    MkSurfaceSimR fR' eqF' rSteps ->
                        case eqF' of Refl -> MkSurfaceSimR (RApp fR' aR) Refl (rStepsAppL rSteps)
surfaceStepToRSteps sigEnv (SETApp e _) (SETApp e' _) _ eq (SSTAppL st) =
    case runtimeResolve sigEnv [] e of
        Nothing -> case eq of {}
        Just eR -> case eq of
            Refl -> case surfaceStepToRSteps sigEnv e e' eR Refl st of
                MkSurfaceSimR eR' eqE' rSteps ->
                    case eqE' of Refl -> MkSurfaceSimR (RUnbox eR') Refl (rStepsUnbox rSteps)
surfaceStepToRSteps sigEnv (SECoApp e _) (SECoApp e' _) _ eq (SSCoAppL st) =
    case runtimeResolve sigEnv [] e of
        Nothing -> case eq of {}
        Just eR -> case eq of
            Refl -> case surfaceStepToRSteps sigEnv e e' eR Refl st of
                MkSurfaceSimR eR' eqE' rSteps ->
                    case eqE' of Refl -> MkSurfaceSimR (RCoApp eR') Refl (rStepsCoApp rSteps)
surfaceStepToRSteps sigEnv (SECoAppR e _) (SECoAppR e' _) _ eq (SSCoAppRL st) =
    case runtimeResolve sigEnv [] e of
        Nothing -> case eq of {}
        Just eR -> case eq of
            Refl -> case surfaceStepToRSteps sigEnv e e' eR Refl st of
                MkSurfaceSimR eR' eqE' rSteps ->
                    case eqE' of Refl -> MkSurfaceSimR (RCoApp eR') Refl (rStepsCoApp rSteps)
surfaceStepToRSteps sigEnv (SECase _ e scrutTy _ salts) (SECase _ e' _ _ _) _ eq (SSCaseScrut st) =
    case inspect (runtimeResolve sigEnv []) e of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just eR) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) scrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAlts sigEnv [] cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (orderRuntimeAlts cnames) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just alts) Refl -> case eq of
                                Refl -> case surfaceStepToRSteps sigEnv e e' eR Refl st of
                                    MkSurfaceSimR eR' eqE' rSteps ->
                                        case eqE' of Refl -> MkSurfaceSimR (RCase eR' alts) Refl (rStepsCaseScrut rSteps)
surfaceStepToRSteps sigEnv (SECaseR _ e scrutTy _ salts) (SECaseR _ e' _ _ _) _ eq (SSCaseRScrut st) =
    case inspect (runtimeResolve sigEnv []) e of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just eR) Refl -> case inspect (sTyHeadCon (sigEnvRaw sigEnv)) scrutTy of
            Reveal Nothing Refl -> case eq of {}
            Reveal (Just d) Refl -> case inspect (lookupDeclAt (sigEnvSig sigEnv)) d of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just (MkNewDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkFamilyDecl _ _ _)) Refl -> case eq of {}
                Reveal (Just (MkCoDecl _ _)) Refl -> case eq of {}
                Reveal (Just (MkDecl _ cs)) Refl -> case inspect (lookupTypeByIdx d) (rawTypes (sigEnvRaw sigEnv)) of
                    Reveal Nothing Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclNew _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclFam _)) Refl -> case eq of {}
                    Reveal (Just (MkTypeMeta _ _ DeclData cnames)) Refl -> case inspect (runtimeAltRs sigEnv [] cnames cs) salts of
                        Reveal Nothing Refl -> case eq of {}
                        Reveal (Just resolved) Refl -> case inspect (orderRuntimeAlts cnames) resolved of
                            Reveal Nothing Refl -> case eq of {}
                            Reveal (Just alts) Refl -> case eq of
                                Refl -> case surfaceStepToRSteps sigEnv e e' eR Refl st of
                                    MkSurfaceSimR eR' eqE' rSteps ->
                                        case eqE' of Refl -> MkSurfaceSimR (RCaseR eR' alts) Refl (rStepsCaseRScrut rSteps)

-- | Multi-step simulation: any direct named 'SurfaceStepsTo' trace simulates as 'RStepsTo'.
surfaceStepsToRSteps ::
    foreach (sigEnv :: SigEnv) (e1 :: SExpr) (e2 :: SExpr) (r1 :: RTerm) ->
    runtimeResolve sigEnv [] e1 :~: Just r1 ->
    SurfaceStepsTo sigEnv e1 e2 ->
    SurfaceSimR sigEnv e2 r1
surfaceStepsToRSteps _ _ _ r1 eq StarRefl = MkSurfaceSimR r1 eq StarRefl
surfaceStepsToRSteps sigEnv e1 e3 r1 eq (StarStep st rest) =
    case surfaceStepTarget e1 st of
        Is e2 -> case surfaceStepToRSteps sigEnv e1 e2 r1 eq st of
            MkSurfaceSimR r2 eq2 steps1 -> case surfaceStepsToRSteps sigEnv e2 e3 r2 eq2 rest of
                MkSurfaceSimR r3 eq3 steps2 -> MkSurfaceSimR r3 eq3 (starTrans steps1 steps2)

surfaceStepTarget :: foreach (e1 :: SExpr) -> SurfaceStep sigEnv e1 e2 -> Is e2
surfaceStepTarget (SEApp (SELam _ x _ b) arg) SSBeta = Is (substSExpr x arg b)
surfaceStepTarget (SEApp (SELamR _ _ x _ b) arg) SSBetaR = Is (substSExpr x arg b)
surfaceStepTarget (SETApp (SETLam a _ b) _) SSTBeta = Is (substSExpr a (SEAbsurd STMatchability (SCoRefl STMatchability)) b)
surfaceStepTarget (SECoApp (SECoLam mnm _ _ b) _) SSCoBeta = Is (substMaybeSExpr mnm (SEAbsurd STMatchability (SCoRefl STMatchability)) b)
surfaceStepTarget (SECoAppR (SECoLamR mnm _ _ b) _) SSCoBetaR = Is (substMaybeSExpr mnm (SEAbsurd STMatchability (SCoRefl STMatchability)) b)
surfaceStepTarget (SECast e _) SSCast = Is e
surfaceStepTarget (SECastR e _) SSCastR = Is e
surfaceStepTarget (SESubMult e _) SSSubMult = Is e
surfaceStepTarget (SENewWrap _ _ e) SSNewWrap = Is e
surfaceStepTarget (SENewUnwrap _ _ e) SSNewUnwrap = Is e
surfaceStepTarget (SEPack _ _ e) SSPack = Is e
surfaceStepTarget (SEUnpack q wnm xnm s p _ body) SSUnpack = Is (SELet q xnm s p (substUnder (xnm : []) wnm (SEAbsurd STMatchability (SCoRefl STMatchability)) body))
surfaceStepTarget (SELet _ x _ e1 e2) SSLet = Is (substSExpr x e1 e2)
surfaceStepTarget (SEFix x a b) SSFix = Is (substSExpr x (SEFix x a b) b)
surfaceStepTarget (SECase _ (SECon _ _ args) _ _ alts) (SSCase _ _ _ _ _ _ _ _ _ findAlt) =
    case extractSAlt alts findAlt of
        MkExtractedSAlt binders body Refl Refl -> Is (substConArgs binders args body)
surfaceStepTarget (SECaseR _ (SECon _ _ args) _ _ alts) (SSCaseR _ _ _ _ _ _ _ _ _ findAlt) =
    case extractSAltR alts findAlt of
        MkExtractedSAltR binders eqNm body Refl Refl Refl ->
            Is (substSExpr eqNm (SEAbsurd STMatchability (SCoRefl STMatchability)) (substConArgsUnder (eqNm : []) binders args body))
surfaceStepTarget (SECaseSolo (SESolo field) arm) SSCaseSolo = Is (SEApp arm field)
surfaceStepTarget (SECaseSolo p arm) (SSCaseSoloScrut st) = case surfaceStepTarget p st of Is p' -> Is (SECaseSolo p' arm)
surfaceStepTarget (SEApp f e) (SSAppL st) = case surfaceStepTarget f st of Is f' -> Is (SEApp f' e)
surfaceStepTarget (SETApp e t) (SSTAppL st) = case surfaceStepTarget e st of Is e' -> Is (SETApp e' t)
surfaceStepTarget (SECoApp e c) (SSCoAppL st) = case surfaceStepTarget e st of Is e' -> Is (SECoApp e' c)
surfaceStepTarget (SECoAppR e rc) (SSCoAppRL st) = case surfaceStepTarget e st of Is e' -> Is (SECoAppR e' rc)
surfaceStepTarget (SECase q e st rt alts) (SSCaseScrut s) = case surfaceStepTarget e s of Is e' -> Is (SECase q e' st rt alts)
surfaceStepTarget (SECaseR q e st rt alts) (SSCaseRScrut s) = case surfaceStepTarget e s of Is e' -> Is (SECaseR q e' st rt alts)

-- | End-to-end simulation from named surface reduction to typed Dependent Core 'StepsTo'.
surfaceStepsToCoreSteps ::
    forall a.
    foreach (sigEnv :: SigEnv) (sig :: Sig) ->
    sigEnvSig sigEnv :~: sig ->
    WfSig sig ->
    foreach (se1 :: SExpr) (se2 :: SExpr) (e1 :: Expr) ->
    runtimeResolve sigEnv [] se1 :~: Just (eraseTerm e1) ->
    HasType sig [] e1 a ->
    SurfaceStepsTo sigEnv se1 se2 ->
    SurfaceCoreSim sigEnv sig se2 e1
surfaceStepsToCoreSteps sigEnv sig Refl ws se1 se2 e1 eqR1 ht ssteps =
    case surfaceStepsToRSteps sigEnv se1 se2 (eraseTerm e1) eqR1 ssteps of
        MkSurfaceSimR r2 eqR2 rSteps -> case reflectSteps sig ws e1 ht rSteps of
            ReflectSteps e2 coreSteps eqE2 -> MkSurfaceCoreSim e2 r2 eqR2 coreSteps eqE2

-- | Determinacy of erased multi-step reduction to a runtime value.
rStepsDetToValue ::
    RStepsTo r0 r1 ->
    RStepsTo r0 v ->
    RValue v ->
    RStepsTo r1 v
rStepsDetToValue StarRefl toV _ = toV
rStepsDetToValue (StarStep st1 _) StarRefl valV = case rValueNoStep valV st1 of {}
rStepsDetToValue (StarStep st1 rest1) (StarStep st2 rest2) valV =
    case rStepUnique st1 st2 of
        Refl -> rStepsDetToValue rest1 rest2 valV

--------------------------------------------------------------------------------
-- Proof 4: Bridge from wrapped surface definitions to closeCheckedDefs
--------------------------------------------------------------------------------

-- | First-order mirror of a 'CheckedDefs Complete' telescope for type-level erasure reasoning.
data DefRuntime
    = DROpaque Expr
    | DRTrans Expr

-- | Apply the erased substitutions of a 'DefRuntime' telescope to a runtime term.
closeDefsRTerm :: List DefRuntime -> RTerm -> RTerm
closeDefsRTerm [] r = r
closeDefsRTerm (DROpaque e : rest) r =
    closeDefsRTerm rest (substRTerm Zero (eraseTerm e) r)
closeDefsRTerm (DRTrans e : rest) r =
    closeDefsRTerm rest (substRTerm Zero RAbsurd (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm e)) r))

-- | Complete checked definition telescope indexed by its first-order 'DefRuntime' mirror.
type CheckedDefsMirrored :: Sig -> List Entry -> List DefRuntime -> Type
data CheckedDefsMirrored sig g drs where
    CDMNil :: CheckedDefsMirrored sig [] []
    CDMOpaque ::
        Is (a :: Ty) ->
        Is (e :: Expr) ->
        HasType sig g e a ->
        CheckedDefsMirrored sig g drs ->
        CheckedDefsMirrored sig (ETerm a : g) (DROpaque e : drs)
    CDMTrans ::
        Is (a :: Ty) ->
        Is (e :: Expr) ->
        HasType sig g e a ->
        CheckedDefsMirrored sig g drs ->
        CheckedDefsMirrored sig (ECoer (TVar Zero) (shiftTy Zero (reflect e)) : ERet a : g) (DRTrans e : drs)

-- | Closed well-typed Core term paired with an erasure proof matching 'closeDefsRTerm'.
type ClosedTermErased :: Sig -> RTerm -> Type
data ClosedTermErased sig rTarget where
    MkClosedTermErased ::
        foreach (closedE :: Expr) (closedA :: Ty) ->
        HasType sig [] closedE closedA ->
        eraseTerm closedE :~: rTarget ->
        ClosedTermErased sig rTarget

-- | Close an open typing derivation using 'closeStepDef' / 'closeStepTransparent' while tracking exact erasure.
closeCheckedDefsErased ::
    foreach (sig :: Sig) (g :: List Entry) (drs :: List DefRuntime) ->
    CheckedDefsMirrored sig g drs ->
    foreach (body :: Expr) (r :: Ty) ->
    HasType sig g body r ->
    ClosedTermErased sig (closeDefsRTerm drs (eraseTerm body))
closeCheckedDefsErased _ [] [] CDMNil body r d = MkClosedTermErased body r d Refl
closeCheckedDefsErased sig (_ : g) (DROpaque _ : drs) (CDMOpaque (Is a) (Is e) de rest) body r d =
    let s = cohEvidence (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e
     in case eraseSubst Zero s body of
            Refl ->
                closeCheckedDefsErased
                    sig
                    g
                    drs
                    rest
                    (substE Zero s body)
                    (substTy Zero s r)
                    (closeStepDef sig g a e body de d)
closeCheckedDefsErased sig (_ : _ : g) (DRTrans _ : drs) (CDMTrans (Is a) (Is e) de rest) body r d =
    let s1 = cohEvidence (shiftRArg Zero (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))) (shiftE Zero e)
        s2 = cohEvidence (RANom (CoRefl (reflect e))) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
     in case eraseSubst Zero s2 (substE (Succ Zero) s1 body) of
            Refl -> case eraseSubst (Succ Zero) s1 body of
                Refl -> case eraseShift Zero e of
                    Refl ->
                        closeCheckedDefsErased
                            sig
                            g
                            drs
                            rest
                            (substE Zero s2 (substE (Succ Zero) s1 body))
                            (substTy Zero s2 (substTy (Succ Zero) s1 r))
                            (closeStepTransparent sig g a e body de d)

closeDefsRLet ::
    foreach (drs :: List DefRuntime) (e :: RTerm) (b :: RTerm) ->
    RStep (closeDefsRTerm drs (RLet e b)) (closeDefsRTerm drs (substRTerm Zero e b))
closeDefsRLet [] _ _ = RSLet
closeDefsRLet (DROpaque d : rest) e b =
    case substSubstRTerm Zero Zero LEZero (eraseTerm d) e b of
        Refl -> closeDefsRLet rest (substRTerm Zero (eraseTerm d) e) (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm d)) b)
closeDefsRLet (DRTrans d : rest) e b =
    case substSubstRTerm Zero (Succ Zero) LEZero (shiftRTerm Zero (eraseTerm d)) e b of
        Refl -> case substSubstRTerm Zero Zero LEZero RAbsurd (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm d)) e) (substRTerm (Succ (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero (eraseTerm d))) b) of
            Refl ->
                closeDefsRLet
                    rest
                    (substRTerm Zero RAbsurd (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm d)) e))
                    (substRTerm (Succ Zero) RAbsurd (substRTerm (Succ (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero (eraseTerm d))) b))

closeDefsRCoBeta ::
    foreach (drs :: List DefRuntime) (b :: RTerm) ->
    RStep (closeDefsRTerm drs (RCoApp (RCoLam b))) (closeDefsRTerm drs (substRTerm Zero RAbsurd b))
closeDefsRCoBeta [] _ = RSCoBeta
closeDefsRCoBeta (DROpaque d : rest) b =
    case substSubstRTerm Zero Zero LEZero (eraseTerm d) RAbsurd b of
        Refl -> closeDefsRCoBeta rest (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm d)) b)
closeDefsRCoBeta (DRTrans d : rest) b =
    case substSubstRTerm Zero (Succ Zero) LEZero (shiftRTerm Zero (eraseTerm d)) RAbsurd b of
        Refl -> case substSubstRTerm Zero Zero LEZero RAbsurd RAbsurd (substRTerm (Succ (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero (eraseTerm d))) b) of
            Refl ->
                closeDefsRCoBeta
                    rest
                    (substRTerm (Succ Zero) RAbsurd (substRTerm (Succ (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero (eraseTerm d))) b))

-- | Verified surface program carrying its closed Core witness and proved 'RStepsTo' link.
type VerifiedSurfaceElab :: SProgram -> Type
data VerifiedSurfaceElab prog where
    MkVerifiedSurfaceElab ::
        foreach (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) ->
        sigEnvSig sigEnv :~: sig ->
        WfSig sig ->
        HasType sig [] closedE closedA ->
        runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
        RStepsTo r0 (eraseTerm closedE) ->
        VerifiedSurfaceElab prog

-- | Verified raw-byte @.dhs@ program pairing in-kernel parsing with 'VerifiedSurfaceElab'.
data VerifiedBytesElab where
    MkVerifiedBytesElab ::
        foreach (prog :: SProgram) ->
        VerifiedSurfaceElab prog ->
        VerifiedBytesElab

-- | First-order witness linking surface definitions to their resolved 'DefRuntime' entries.
type DefsEraseLink :: SigEnv -> List SDef -> Scope -> List DefRuntime -> Scope -> List DefRuntime -> Type
data DefsEraseLink sigEnv defs sc0 drs0 sc drs where
    DELNil :: DefsEraseLink sigEnv [] sc drs sc drs
    DELOpaque ::
        Is (e :: Expr) ->
        runtimeResolve sigEnv (scopeNames sc0) se :~: Just (eraseTerm e) ->
        DefsEraseLink sigEnv rest (pushName nm sc0) (DROpaque e : drs0) sc drs ->
        DefsEraseLink sigEnv (SDefOpaque nm sty se : rest) sc0 drs0 sc drs
    DELTrans ::
        Is (ty :: Ty) ->
        Is (e :: Expr) ->
        runtimeResolve sigEnv (scopeNames sc0) se :~: Just (eraseTerm e) ->
        DefsEraseLink
            sigEnv
            rest
            (MkScopeEntry (Just eqNm) NoTrans : MkScopeEntry (Just nm) (HasTrans ty e) : sc0)
            (DRTrans e : drs0)
            sc
            drs ->
        DefsEraseLink sigEnv (SDefTransparent nm eqNm sty se : rest) sc0 drs0 sc drs

data AlignedWrapRes sigEnv drs0 drs defs sc0 entry entryR where
    MkAlignedWrapRes ::
        foreach (rWrap :: RTerm) ->
        runtimeResolve sigEnv (scopeNames sc0) (wrapSurfaceDefs defs entry) :~: Just rWrap ->
        RStepsTo (closeDefsRTerm drs0 rWrap) (closeDefsRTerm drs entryR) ->
        AlignedWrapRes sigEnv drs0 drs defs sc0 entry entryR

wrapDefsLink ::
    foreach (sigEnv :: SigEnv) (defs :: List SDef) (sc0 :: Scope) (drs0 :: List DefRuntime) (sc :: Scope) (drs :: List DefRuntime) (entry :: SExpr) (entryR :: RTerm) ->
    DefsEraseLink sigEnv defs sc0 drs0 sc drs ->
    runtimeResolve sigEnv (scopeNames sc) entry :~: Just entryR ->
    AlignedWrapRes sigEnv drs0 drs defs sc0 entry entryR
wrapDefsLink _ [] _ _ _ _ _ entryR DELNil eqEntry = MkAlignedWrapRes entryR eqEntry StarRefl
wrapDefsLink sigEnv (SDefOpaque nm _ _ : rest) sc0 drs0 sc drs entry entryR (DELOpaque (Is e) eqBody linkRest) eqEntry =
    case wrapDefsLink sigEnv rest (pushName nm sc0) (DROpaque e : drs0) sc drs entry entryR linkRest eqEntry of
        MkAlignedWrapRes rRest eqRest stepsRest ->
            case eqBody of
                Refl -> case eqRest of
                    Refl ->
                        MkAlignedWrapRes
                            (RLet (eraseTerm e) rRest)
                            Refl
                            (StarStep (closeDefsRLet drs0 (eraseTerm e) rRest) stepsRest)
wrapDefsLink sigEnv (SDefTransparent nm eqNm _ _ : rest) sc0 drs0 sc drs entry entryR (DELTrans (Is ty) (Is e) eqBody linkRest) eqEntry =
    case wrapDefsLink
        sigEnv
        rest
        (MkScopeEntry (Just eqNm) NoTrans : MkScopeEntry (Just nm) (HasTrans ty e) : sc0)
        (DRTrans e : drs0)
        sc
        drs
        entry
        entryR
        linkRest
        eqEntry of
        MkAlignedWrapRes rRest eqRest stepsRest ->
            case eqBody of
                Refl -> case eqRest of
                    Refl ->
                        let bR = eraseTerm e
                            st1 = closeDefsRLet drs0 bR (RCoApp (RCoLam rRest))
                            st2 = closeDefsRCoBeta drs0 (substRTerm (Succ Zero) (shiftRTerm Zero bR) rRest)
                         in MkAlignedWrapRes
                                (RLet bR (RCoApp (RCoLam rRest)))
                                Refl
                                (StarStep st1 (StarStep st2 stepsRest))

-- | Intermediate package returned by 'elaborateAlignedDefs' for a definition telescope.
data AlignedDefsBox sigEnv sig (defs :: List SDef) (sc0 :: Scope) (drs0 :: List DefRuntime) where
    MkAlignedDefsBox ::
        foreach (n :: Nat) (g :: IC.Context n) (sc :: Scope) (drs :: List DefRuntime) ->
        WfCtx sig (IC.forgetContext g) ->
        CheckedDefsMirrored sig (IC.forgetContext g) drs ->
        DefsEraseLink sigEnv defs sc0 drs0 sc drs ->
        AlignedDefsBox sigEnv sig defs sc0 drs0

elaborateAlignedDefs ::
    foreach (sigEnv :: SigEnv) (sig :: Sig) ->
    CheckRoles sig ->
    foreach (n :: Nat) (g :: IC.Context n) (sc :: Scope) (drs :: List DefRuntime) ->
    WfCtx sig (IC.forgetContext g) ->
    CheckedDefsMirrored sig (IC.forgetContext g) drs ->
    foreach (defs :: List SDef) ->
    ElabResult (AlignedDefsBox sigEnv sig defs sc drs)
elaborateAlignedDefs _ _ _ n g sc drs wg mir [] =
    ElabOk (MkAlignedDefsBox n g sc drs wg mir DELNil)
elaborateAlignedDefs sigEnv sig cr n g sc drs wg mir (SDefOpaque nm sty se : rest) =
    case resolveTy sigEnv sc sty of
        ElabErr err -> ElabErr err
        ElabOk ty -> case resolveExprWithRuntime sigEnv sc se of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime e eqBodyR) -> case I.elaborateTy n n ty of
                Nothing -> ElabErr (ErrDefScopeFailed nm)
                Just (I.ImageTy (Is t) Refl) -> case I.elaborateE n n e of
                    Nothing -> ElabErr (ErrDefScopeFailed nm)
                    Just (I.ImageE (Is body) Refl) -> case extendCheckedIn sig cr g wg t body of
                        Nothing -> ElabErr (ErrDefBodyFailed nm)
                        Just (CheckedExt wg1 _ de) ->
                            let mir1 = CDMOpaque (Is (I.forgetTy t)) (Is (I.forgetE body)) de mir
                             in case elaborateAlignedDefs sigEnv sig cr (Succ n) (IC.Extend (IC.TermVar t) g) (pushName nm sc) (DROpaque (I.forgetE body) : drs) wg1 mir1 rest of
                                    ElabErr err -> ElabErr err
                                    ElabOk (MkAlignedDefsBox n' g' sc' drs' wg' mir' linkRest) ->
                                        ElabOk (MkAlignedDefsBox n' g' sc' drs' wg' mir' (DELOpaque (Is (I.forgetE body)) eqBodyR linkRest))
elaborateAlignedDefs sigEnv sig cr n g sc drs wg mir (SDefTransparent nm eqNm sty se : rest) =
    case resolveTy sigEnv sc sty of
        ElabErr err -> ElabErr err
        ElabOk ty -> case resolveExprWithRuntime sigEnv sc se of
            ElabErr err -> ElabErr err
            ElabOk (MkResolvedExprWithRuntime e eqBodyR) -> case I.elaborateTy n n ty of
                Nothing -> ElabErr (ErrDefScopeFailed nm)
                Just (I.ImageTy (Is t) Refl) -> case I.elaborateE n n e of
                    Nothing -> ElabErr (ErrDefScopeFailed nm)
                    Just (I.ImageE (Is body) Refl) -> case extendTransparentIn sig cr g wg t body of
                        Nothing -> ElabErr (ErrDefBodyFailed nm)
                        Just (TransparentExt (Is g2) eq2 wg2 _ de) -> case eq2 of
                            Refl ->
                                let mir2 = CDMTrans (Is (I.forgetTy t)) (Is (I.forgetE body)) de mir
                                 in case elaborateAlignedDefs
                                        sigEnv
                                        sig
                                        cr
                                        (Succ (Succ n))
                                        g2
                                        (MkScopeEntry (Just eqNm) NoTrans : MkScopeEntry (Just nm) (HasTrans (I.forgetTy t) (I.forgetE body)) : sc)
                                        (DRTrans (I.forgetE body) : drs)
                                        wg2
                                        mir2
                                        rest of
                                        ElabErr err -> ElabErr err
                                        ElabOk (MkAlignedDefsBox n' g' sc' drs' wg' mir' linkRest) ->
                                            ElabOk (MkAlignedDefsBox n' g' sc' drs' wg' mir' (DELTrans (Is (I.forgetTy t)) (Is (I.forgetE body)) eqBodyR linkRest))
elaborateAlignedDefs _ _ _ _ _ _ _ _ _ (SDefAssumed nm _ : _) = ElabErr (ErrAssumedNotAllowed nm)

{- | Elaborate a complete surface program and produce its verified 'WfSig',
closed 'HasType', and proved 'RStepsTo' link between 'wrapSurfaceProgram' and
'closeCheckedDefs'.
-}
elaborateVerifiedSurface :: foreach (prog :: SProgram) -> ElabResult (VerifiedSurfaceElab prog)
elaborateVerifiedSurface (SProgram decls defs entry) =
    case resolveSig decls of
        ElabErr err -> ElabErr err
        ElabOk (MkSigEnv raw sig) -> case wfSig sig of
            Nothing -> ElabErr ErrIllFormedSig
            Just ws ->
                let cr = checkedRolesOf sig ws
                 in case elaborateAlignedDefs (MkSigEnv raw sig) sig cr Zero IC.Empty [] [] EmptyCtx CDMNil defs of
                        ElabErr err -> ElabErr err
                        ElabOk (MkAlignedDefsBox n g sc drs wg mir link) ->
                            case resolveExprWithRuntime (MkSigEnv raw sig) sc entry of
                                ElabErr err -> ElabErr err
                                ElabOk (MkResolvedExprWithRuntime openE eqEntryR) -> case I.elaborateE n n openE of
                                    Nothing -> ElabErr ErrEntryScopeFailed
                                    Just (I.ImageE (Is scopedEntry) Refl) -> case synthInContext sig cr g wg scopedEntry of
                                        Nothing -> ElabErr ErrEntryCheckFailed
                                        Just (InferredIn (Is openTy) openD) ->
                                            case wrapDefsLink (MkSigEnv raw sig) defs [] [] sc drs entry (eraseTerm (I.forgetE scopedEntry)) link eqEntryR of
                                                MkAlignedWrapRes r0 eqR0 toClosedR ->
                                                    case closeCheckedDefsErased sig (IC.forgetContext g) drs mir (I.forgetE scopedEntry) (I.forgetTy openTy) openD of
                                                        MkClosedTermErased closedE closedA closedD eqErase ->
                                                            case eqErase of
                                                                Refl ->
                                                                    ElabOk
                                                                        ( MkVerifiedSurfaceElab
                                                                            sig
                                                                            closedE
                                                                            closedA
                                                                            (MkSigEnv raw sig)
                                                                            r0
                                                                            Refl
                                                                            ws
                                                                            closedD
                                                                            eqR0
                                                                            toClosedR
                                                                        )

-- | Parse raw @.dhs@ bytes in-kernel and elaborate into 'VerifiedBytesElab'.
elaborateVerifiedBytes :: List Binary -> BytesResult VerifiedBytesElab
elaborateVerifiedBytes bs = case parseProgram bs of
    ParseErr err -> BytesErr (BytesParseErr err)
    ParseOk prog -> case elaborateVerifiedSurface prog of
        ElabErr err -> BytesErr (BytesElabErr err)
        ElabOk velab -> BytesOk (MkVerifiedBytesElab prog velab)

{- | Combine 'VerifiedSurfaceElab' with any direct named 'SurfaceStepsTo' trace
reaching a runtime value @vSurf@ to obtain a closed Core 'StepsTo' trace.
-}
verifiedSurfaceToCoreSteps ::
    foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) (vSurf :: SExpr) (vR :: RTerm) ->
    WfSig sig ->
    HasType sig [] closedE closedA ->
    runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
    RStepsTo r0 (eraseTerm closedE) ->
    SurfaceStepsTo sigEnv (wrapSurfaceProgram prog) vSurf ->
    runtimeResolve sigEnv [] vSurf :~: Just vR ->
    RValue vR ->
    ReflectSteps sig closedE vR
verifiedSurfaceToCoreSteps prog sig closedE _ sigEnv r0 vSurf vR ws closedD eqR0 wrapToClosed ssteps eqV valV =
    case surfaceStepsToRSteps sigEnv (wrapSurfaceProgram prog) vSurf r0 eqR0 ssteps of
        MkSurfaceSimR rEnd eqEnd r0ToEnd ->
            case eqEnd of
                Refl -> case eqV of
                    Refl ->
                        reflectSteps
                            sig
                            ws
                            closedE
                            closedD
                            (rStepsDetToValue wrapToClosed r0ToEnd valV)
