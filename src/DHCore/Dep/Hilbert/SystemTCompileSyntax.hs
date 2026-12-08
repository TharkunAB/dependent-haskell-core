{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and source-table helpers for the typed System T
fragment compiler ("DHCore.Dep.Hilbert.SystemTCompile").

This module stays strictly plain-ADT so GHC compiles checked equations for
every type-level helper before "DHCore.Dep.Hilbert.SystemTCompile" uses them
in GADT indices and proofs.

See Note [Acyclic System T type descriptors] and
Note [Open System T combinators and bracket abstraction].
-}
module DHCore.Dep.Hilbert.SystemTCompileSyntax (
    -- * Open System T combinators and bracket abstraction
    TOpen (..),
    TIOpen,
    tIOpen,
    dropZeroTOVar (..),
    dropZeroTOAppJust (..),
    dropZeroTOApp (..),
    dropZeroTO (..),
    absTOVar (..),
    absTOAppPick (..),
    absTOAppVar (..),
    absTOApp (..),
    absTOPick (..),
    absTO (..),
    closeTO (..),
    nthTTerm (..),
    substTO (..),
    natToTOpen (..),
    zeroOfTOpen (..),
    recStepTO (..),
    appZOptApp (..),
    appZOpt (..),
    drop2ZPick2 (..),
    drop2ZPick1 (..),
    drop2ZTO (..),
    recStepOptPick2 (..),
    recStepOptPick1 (..),
    recStepOptTO (..),
    applyErasedTO (..),
    applyWrapTag (..),
    applyWrapTO (..),
    enumSwitchTO1 (..),
    enumSwitchTO (..),
    natCaseTO (..),
    natCaseRTO (..),
    matchCaseTO (..),

    -- * Acyclic System T type descriptors and signature tables
    SysTTyDesc (..),
    SysTDeclDesc (..),
    SysTSigTable,
    appendTbl (..),
    lenTbl (..),
    descToTTy (..),
    descToSkel (..),
    lookupDeclDesc (..),
    declDescToTyDesc (..),
    skelToDescCon (..),
    skelToDesc (..),
    skelToDescArr (..),
    skelToDescArr2 (..),
    skelToDescBox (..),
    skelToDescCoArr (..),
    skelToDescCoArrR (..),
    wrapSlotDesc (..),
    wrapSlotsDesc (..),
    wrapOneFieldSlot (..),
    wrapOneFieldDesc (..),

    -- * Layer-2 primitive-recursion variable modes
    VarMode (..),
    varModeToTTy (..),
    varModesToTTys (..),

    -- * Runtime RTerm helpers for adequacy
    shiftRTermN (..),
    closeRAt (..),
    closeR (..),
    natToRCon (..),
    wrapFinishTag (..),
    wrapFinishAlt (..),
    wrapUnwrapTag (..),
    wrapUnwrapAlt (..),
    unwrapR (..),
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..), shiftRTerm (..), substRTerm (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTerm (..), TTy (..))
import DHCore.Dep.Logical.Skeleton (SkelTy (..))
import DHCore.Dep.Sig (Slot (..))
import DHCore.Dep.Syntax (SlotTag (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Acyclic System T type descriptors]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'SysTTyDesc' is a finite, strictly positive plain algebraic datatype that
describes every Level-0 Dependent Core type admitted by the monomorphic Gödel
System T fragment:

  * 'TDNat d': Peano natural numbers @data Nat = Z | S Nat@ at declaration @d@.
  * 'TDEnum d k ords': finite enumerations (including empty @Void@ with @k = 0@,
    @Unit@, @Bool@, and index-refined nullary GADTs) with @k@ constructors
    whose slot orders @ords@ contain only erased slots.
  * 'TDMatch': built-in 'TMatchability' (@Matchable = 0@, @Unmatchable = 1@).
  * 'TDWrap d ord inner': acyclic single-constructor algebraic wrappers with
    zero kept 'KType' parameters and exactly one runtime 'SField' whose
    descriptor is the strictly smaller @inner :: SysTTyDesc@.
  * 'TDArr', 'TDBox', 'TDCoArr', 'TDCoArrR': ordinary/retained functions,
    erased index quantifiers, and nominal/representational coercion arrows.

Because 'SysTTyDesc' is an inductive datatype, 'TDWrap' cannot form self-cycles
(@data Loop = MkLoop Loop@) or mutual cycles (@A <-> B@). Both 'descToTTy' and
the runtime adequacy relation 'RAdeq' recurse structurally on 'SysTTyDesc' with
zero fuel and zero non-positive datatype declarations.

Acyclic monomorphic newtypes ('MkNewDecl') unfold transparently inside
"DHCore.Dep.Logical.Skeleton" ('skel0'), so they require no dedicated
'SysTTyDesc' constructor and compile with zero runtime overhead.
-}

{- Note [Open System T combinators and bracket abstraction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"DHCore.Dep.Hilbert.SystemT" defines closed combinatory System T terms
('TTerm', 'HasSysT'). To compile open Dependent Core terms while keeping exact
1-to-1 de Bruijn alignment with the kernel context @g :: List Entry@,
'TOpen' adds de Bruijn variables ('TOVar') to the System T combinator basis.

'absTO' performs classic Turner/Curry bracket abstraction of variable @Zero@,
eliminating every binder into 'TOS' and 'TOK' without introducing any fixed-point
combinator. Every closed 'TOpen' converts directly to 'TTerm' via 'closeTO'.
-}

--------------------------------------------------------------------------------
-- Open System T combinators and bracket abstraction
--------------------------------------------------------------------------------

-- | Open Gödel System T combinators with de Bruijn variables (no @Y@).
data TOpen
    = TOVar Nat
    | TOS
    | TOK
    | TOZ
    | TOSucc
    | TORec
    | TOApp TOpen TOpen
    deriving (Eq, Show)

-- | Type-level abbreviation for open identity combinator @I = S K K@.
type TIOpen = TOApp (TOApp TOS TOK) TOK

-- | Derived identity combinator @I = S K K@ in 'TOpen'.
tIOpen :: TOpen
tIOpen = TOApp (TOApp TOS TOK) TOK

-- | Remove variable @Zero@ from a 'TOVar' node, decrementing remaining indices.
dropZeroTOVar :: Nat -> Maybe TOpen
dropZeroTOVar Zero = Nothing
dropZeroTOVar (Succ n) = Just (TOVar n)

-- | Combine a 'Just' function result with an argument result for 'dropZeroTO'.
dropZeroTOAppJust :: TOpen -> Maybe TOpen -> Maybe TOpen
dropZeroTOAppJust f' (Just e') = Just (TOApp f' e')
dropZeroTOAppJust _ Nothing = Nothing

-- | Combine 'dropZeroTO' results across an application node.
dropZeroTOApp :: Maybe TOpen -> Maybe TOpen -> Maybe TOpen
dropZeroTOApp (Just f') me = dropZeroTOAppJust f' me
dropZeroTOApp Nothing _ = Nothing

-- | Remove variable @Zero@ from an open term if it does not occur free.
dropZeroTO :: TOpen -> Maybe TOpen
dropZeroTO (TOVar n) = dropZeroTOVar n
dropZeroTO TOS = Just TOS
dropZeroTO TOK = Just TOK
dropZeroTO TOZ = Just TOZ
dropZeroTO TOSucc = Just TOSucc
dropZeroTO TORec = Just TORec
dropZeroTO (TOApp f e) = dropZeroTOApp (dropZeroTO f) (dropZeroTO e)

-- | Abstract de Bruijn variable @Zero@ from a 'TOVar' node.
absTOVar :: Nat -> TOpen
absTOVar Zero = TOApp (TOApp TOS TOK) TOK
absTOVar (Succ n) = TOApp TOK (TOVar n)

-- | Choose between eta-contraction @f'@ and @S af ae@ for @TOApp f (TOVar Zero)@.
absTOAppPick :: Maybe TOpen -> TOpen -> TOpen -> TOpen
absTOAppPick (Just f') _ _ = f'
absTOAppPick Nothing af ae = TOApp (TOApp TOS af) ae

-- | Dispatch eta-contraction on a 'TOVar' argument of an application.
absTOAppVar :: TOpen -> Nat -> TOpen -> TOpen -> TOpen
absTOAppVar f Zero af ae = absTOAppPick (dropZeroTO f) af ae
absTOAppVar _ (Succ _) af ae = TOApp (TOApp TOS af) ae

-- | Abstract variable @Zero@ from an application @TOApp f e@ in which @Zero@ occurs.
absTOApp :: TOpen -> TOpen -> TOpen -> TOpen -> TOpen
absTOApp f (TOVar n) af ae = absTOAppVar f n af ae
absTOApp _ TOS af ae = TOApp (TOApp TOS af) ae
absTOApp _ TOK af ae = TOApp (TOApp TOS af) ae
absTOApp _ TOZ af ae = TOApp (TOApp TOS af) ae
absTOApp _ TOSucc af ae = TOApp (TOApp TOS af) ae
absTOApp _ TORec af ae = TOApp (TOApp TOS af) ae
absTOApp _ (TOApp _ _) af ae = TOApp (TOApp TOS af) ae

-- | Choose between @K o'@ (when @Zero@ is unused) and the fallback abstraction.
absTOPick :: Maybe TOpen -> TOpen -> TOpen
absTOPick (Just o') _ = TOApp TOK o'
absTOPick Nothing fallback = fallback

{- | Abstract de Bruijn variable @Zero@ from an open System T combinator term,
applying the @K@-shortcut when @Zero@ is unused and eta-contraction on
@TOApp f (TOVar Zero)@ when @Zero@ is unused in @f@.
-}
absTO :: TOpen -> TOpen
absTO (TOVar n) = absTOVar n
absTO TOS = TOApp TOK TOS
absTO TOK = TOApp TOK TOK
absTO TOZ = TOApp TOK TOZ
absTO TOSucc = TOApp TOK TOSucc
absTO TORec = TOApp TOK TORec
absTO (TOApp f e) =
    absTOPick
        (dropZeroTO (TOApp f e))
        (absTOApp f e (absTO f) (absTO e))

-- | Convert a closed 'TOpen' term to a closed 'TTerm' (out-of-scope variables default to 'TZ').
closeTO :: TOpen -> TTerm
closeTO (TOVar _) = TZ
closeTO TOS = TS
closeTO TOK = TK
closeTO TOZ = TZ
closeTO TOSucc = TSucc
closeTO TORec = TRec
closeTO (TOApp f e) = TApp (closeTO f) (closeTO e)

-- | Look up a closing System T term at de Bruijn index @n@, defaulting to 'TZ'.
nthTTerm :: Nat -> List TTerm -> TTerm
nthTTerm _ [] = TZ
nthTTerm Zero (u : _) = u
nthTTerm (Succ n) (_ : us) = nthTTerm n us

-- | Close an open System T combinator term by substituting @us@ for 'TOVar'.
substTO :: List TTerm -> TOpen -> TTerm
substTO us (TOVar n) = nthTTerm n us
substTO _ TOS = TS
substTO _ TOK = TK
substTO _ TOZ = TZ
substTO _ TOSucc = TSucc
substTO _ TORec = TRec
substTO us (TOApp f e) = TApp (substTO us f) (substTO us e)

-- | Encode a Peano 'Nat' as an open System T numeral.
natToTOpen :: Nat -> TOpen
natToTOpen Zero = TOZ
natToTOpen (Succ n) = TOApp TOSucc (natToTOpen n)

-- | Canonical closed inhabitant of any System T type (used for vacuous 'Void' matches).
zeroOfTOpen :: TTy -> TOpen
zeroOfTOpen TNat = TOZ
zeroOfTOpen (TArr _ b) = TOApp TOK (zeroOfTOpen b)

-- | Adapt a curried step body @h :: res -> arg -> m -> res@ into @TRec@'s @m -> res -> res@.
recStepTO :: TOpen -> TOpen
recStepTO oH =
    TOApp
        ( TOApp
            TOS
            ( TOApp
                (TOApp TOS (TOApp TOK TOS))
                (TOApp (TOApp TOS (TOApp TOK (TOApp TOS oH))) (TOApp (TOApp TOS (TOApp TOK TOK)) TOSucc))
            )
        )
        TOK

-- | Dispatch @appZOpt@ on an application @TOApp f e@, collapsing @(K body) Z -> body@.
appZOptApp :: TOpen -> TOpen -> TOpen
appZOptApp TOK body = body
appZOptApp (TOVar x) e = TOApp (TOApp (TOVar x) e) TOZ
appZOptApp TOS e = TOApp (TOApp TOS e) TOZ
appZOptApp TOZ e = TOApp (TOApp TOZ e) TOZ
appZOptApp TOSucc e = TOApp (TOApp TOSucc e) TOZ
appZOptApp TORec e = TOApp (TOApp TORec e) TOZ
appZOptApp (TOApp f1 f2) e = TOApp (TOApp (TOApp f1 f2) e) TOZ

-- | Apply dummy 'TOZ' to an open term, collapsing @(K body) Z@ directly to @body@.
appZOpt :: TOpen -> TOpen
appZOpt (TOApp f e) = appZOptApp f e
appZOpt (TOVar x) = TOApp (TOVar x) TOZ
appZOpt TOS = TOApp TOS TOZ
appZOpt TOK = TOApp TOK TOZ
appZOpt TOZ = TOApp TOZ TOZ
appZOpt TOSucc = TOApp TOSucc TOZ
appZOpt TORec = TOApp TORec TOZ

-- | Second step of 'drop2ZTO'.
drop2ZPick2 :: TOpen -> Maybe TOpen -> TOpen
drop2ZPick2 _ (Just o2) = o2
drop2ZPick2 oZ Nothing = TOApp (TOApp (absTO (absTO oZ)) TOZ) TOZ

-- | First step of 'drop2ZTO'.
drop2ZPick1 :: TOpen -> Maybe TOpen -> TOpen
drop2ZPick1 oZ (Just o1) = drop2ZPick2 oZ (dropZeroTO o1)
drop2ZPick1 oZ Nothing = TOApp (TOApp (absTO (absTO oZ)) TOZ) TOZ

{- | Close two dummy leading 'TNat' variables in a primitive-recursion base
branch, dropping them directly when unused instead of emitting @(K (K oZ)) Z Z@.
-}
drop2ZTO :: TOpen -> TOpen
drop2ZTO oZ = drop2ZPick1 oZ (dropZeroTO oZ)

-- | Second step of 'recStepOptTO'.
recStepOptPick2 :: TOpen -> Maybe TOpen -> TOpen
recStepOptPick2 _ (Just o2) = TOApp TOK (absTO o2)
recStepOptPick2 oStep Nothing = recStepTO (absTO (absTO (absTO oStep)))

-- | First step of 'recStepOptTO'.
recStepOptPick1 :: TOpen -> Maybe TOpen -> TOpen
recStepOptPick1 oStep (Just o1) = recStepOptPick2 oStep (dropZeroTO o1)
recStepOptPick1 oStep Nothing = recStepTO (absTO (absTO (absTO oStep)))

{- | Compile a primitive-recursion step body @oStep@ (in context @m : n : r : g@)
into @TRec@'s @m -> r -> r@ step combinator, collapsing directly to @K (absTO o2)@
whenever @m@ and @n@ are unused.
-}
recStepOptTO :: TOpen -> TOpen
recStepOptTO oStep = recStepOptPick1 oStep (dropZeroTO oStep)

-- | Strip erased constructor telescope slots by applying dummy 'TOZ' arguments.
applyErasedTO :: List SlotTag -> TOpen -> TOpen
applyErasedTO [] f = f
applyErasedTO (_ : ord) f = applyErasedTO ord (TOApp f TOZ)

-- | Dispatch one slot tag of a wrapper case alternative.
applyWrapTag :: SlotTag -> List SlotTag -> TOpen -> TOpen -> TOpen
applyWrapTag TagTm ord f arg = applyErasedTO ord (TOApp f arg)
applyWrapTag TagTy ord f arg = applyWrapTO ord (TOApp f TOZ) arg
applyWrapTag TagTyK ord f arg = applyWrapTO ord (TOApp f TOZ) arg
applyWrapTag TagTyArr ord f arg = applyWrapTO ord (TOApp f TOZ) arg
applyWrapTag TagCo ord f arg = applyWrapTO ord (TOApp f TOZ) arg
applyWrapTag TagPrim ord f arg = applyWrapTO ord (TOApp f TOZ) arg

-- | Apply a wrapper case alternative across erased slots and one runtime field @arg@.
applyWrapTO :: List SlotTag -> TOpen -> TOpen -> TOpen
applyWrapTO [] f _ = f
applyWrapTO (t : ord) f arg = applyWrapTag t ord f arg

-- | Dispatch a non-empty list of finite-enumeration branch bodies.
enumSwitchTO1 :: TTy -> TOpen -> List TOpen -> TOpen
enumSwitchTO1 _ o0 [] = TOApp TOK o0
enumSwitchTO1 tR o0 (o1 : rest) =
    TOApp (TOApp TORec o0) (TOApp (TOApp TOS (TOApp TOK TOK)) (enumSwitchTO1 tR o1 rest))

{- | Compile a list of finite-enumeration branch bodies into a function
@TNat -> tR@ using iterated 'TORec'.
-}
enumSwitchTO :: TTy -> List TOpen -> TOpen
enumSwitchTO tR [] = TOApp TOK (zeroOfTOpen tR)
enumSwitchTO tR (o0 : rest) = enumSwitchTO1 tR o0 rest

-- | Compile an ordinary non-recursive 'Nat' case into @TRec oZ (S (K K) oS) oe@.
natCaseTO :: TOpen -> TOpen -> TOpen -> TOpen
natCaseTO oZ oS oe =
    TOApp (TOApp (TOApp TORec oZ) (TOApp (TOApp TOS (TOApp TOK TOK)) oS)) oe

-- | Compile a retained 'Nat' case into @TRec (oZ Z) (S (K K) (S oS (K Z))) oe@.
natCaseRTO :: TOpen -> TOpen -> TOpen -> TOpen
natCaseRTO oZ oS oe =
    TOApp
        ( TOApp
            (TOApp TORec (TOApp oZ TOZ))
            (TOApp (TOApp TOS (TOApp TOK TOK)) (TOApp (TOApp TOS oS) (TOApp TOK TOZ)))
        )
        oe

-- | Compile a 'TMatchability' case into @TRec om (K (K ou)) oe@.
matchCaseTO :: TOpen -> TOpen -> TOpen -> TOpen
matchCaseTO om ou oe =
    TOApp (TOApp (TOApp TORec om) (TOApp TOK (TOApp TOK ou))) oe

--------------------------------------------------------------------------------
-- Acyclic System T type descriptors and signature tables
--------------------------------------------------------------------------------

-- | Acyclic monomorphic System T type descriptor. See Note [Acyclic System T type descriptors].
data SysTTyDesc
    = TDNat Nat
    | TDEnum Nat Nat (List (List SlotTag))
    | TDMatch
    | TDWrap Nat (List SlotTag) SysTTyDesc
    | TDArr SysTTyDesc SysTTyDesc
    | TDBox SysTTyDesc
    | TDCoArr SysTTyDesc
    | TDCoArrR SysTTyDesc
    deriving (Eq, Show)

-- | Per-declaration classification entry in a System T signature table.
data SysTDeclDesc
    = SDNat
    | SDEnum Nat (List (List SlotTag))
    | SDWrap (List SlotTag) SysTTyDesc
    deriving (Eq, Show)

-- | Signature table mapping each declaration index to its optional System T shape.
type SysTSigTable = List (Maybe SysTDeclDesc)

-- | Append two signature tables.
appendTbl :: SysTSigTable -> SysTSigTable -> SysTSigTable
appendTbl [] ys = ys
appendTbl (x : xs) ys = x : appendTbl xs ys

-- | Length of a signature table prefix.
lenTbl :: SysTSigTable -> Nat
lenTbl [] = Zero
lenTbl (_ : xs) = Succ (lenTbl xs)

-- | Map an acyclic System T descriptor to its target Gödel System T type.
descToTTy :: SysTTyDesc -> TTy
descToTTy (TDNat _) = TNat
descToTTy (TDEnum _ _ _) = TNat
descToTTy TDMatch = TNat
descToTTy (TDWrap _ _ inner) = descToTTy inner
descToTTy (TDArr a b) = TArr (descToTTy a) (descToTTy b)
descToTTy (TDBox b) = TArr TNat (descToTTy b)
descToTTy (TDCoArr b) = TArr TNat (descToTTy b)
descToTTy (TDCoArrR b) = TArr TNat (descToTTy b)

-- | Recover the underlying 'SkelTy' of a System T type descriptor.
descToSkel :: SysTTyDesc -> SkelTy
descToSkel (TDNat d) = SKCon d []
descToSkel (TDEnum d _ _) = SKCon d []
descToSkel TDMatch = SKMatch
descToSkel (TDWrap d _ _) = SKCon d []
descToSkel (TDArr a b) = SKArr (descToSkel a) (descToSkel b)
descToSkel (TDBox b) = SKBox (descToSkel b)
descToSkel (TDCoArr b) = SKCoArr (descToSkel b)
descToSkel (TDCoArrR b) = SKCoArrR (descToSkel b)

-- | Look up declaration @d@ in a System T signature table.
lookupDeclDesc :: SysTSigTable -> Nat -> Maybe SysTDeclDesc
lookupDeclDesc [] _ = Nothing
lookupDeclDesc (entry : _) Zero = entry
lookupDeclDesc (_ : rest) (Succ d) = lookupDeclDesc rest d

-- | Convert a declaration classification entry into a 'SysTTyDesc'.
declDescToTyDesc :: Nat -> Maybe SysTDeclDesc -> Maybe SysTTyDesc
declDescToTyDesc _ Nothing = Nothing
declDescToTyDesc d (Just SDNat) = Just (TDNat d)
declDescToTyDesc d (Just (SDEnum k ords)) = Just (TDEnum d k ords)
declDescToTyDesc d (Just (SDWrap ord inner)) = Just (TDWrap d ord inner)

-- | Combine two optional descriptors into 'TDArr'.
skelToDescArr2 :: SysTTyDesc -> Maybe SysTTyDesc -> Maybe SysTTyDesc
skelToDescArr2 _ Nothing = Nothing
skelToDescArr2 da (Just db) = Just (TDArr da db)

-- | Sequencing helper for 'SKArr' in 'skelToDesc'.
skelToDescArr :: SysTSigTable -> SkelTy -> Maybe SysTTyDesc -> Maybe SysTTyDesc
skelToDescArr _ _ Nothing = Nothing
skelToDescArr tbl b (Just da) = skelToDescArr2 da (skelToDesc tbl b)

-- | Lift a body descriptor through 'TDBox'.
skelToDescBox :: Maybe SysTTyDesc -> Maybe SysTTyDesc
skelToDescBox Nothing = Nothing
skelToDescBox (Just db) = Just (TDBox db)

-- | Lift a body descriptor through 'TDCoArr'.
skelToDescCoArr :: Maybe SysTTyDesc -> Maybe SysTTyDesc
skelToDescCoArr Nothing = Nothing
skelToDescCoArr (Just db) = Just (TDCoArr db)

-- | Lift a body descriptor through 'TDCoArrR'.
skelToDescCoArrR :: Maybe SysTTyDesc -> Maybe SysTTyDesc
skelToDescCoArrR Nothing = Nothing
skelToDescCoArrR (Just db) = Just (TDCoArrR db)

-- | Check that a 'SKCon' carries zero kept 'KType' parameters and look up its descriptor.
skelToDescCon :: SysTSigTable -> Nat -> List SkelTy -> Maybe SysTTyDesc
skelToDescCon tbl d [] = declDescToTyDesc d (lookupDeclDesc tbl d)
skelToDescCon _ _ (_ : _) = Nothing

-- | Map an erased Level-0 type shape 'SkelTy' into a 'SysTTyDesc', failing closed outside the fragment.
skelToDesc :: SysTSigTable -> SkelTy -> Maybe SysTTyDesc
skelToDesc _ SKMatch = Just TDMatch
skelToDesc _ SKMult = Nothing
skelToDesc _ (SKPrim _) = Nothing
skelToDesc tbl (SKArr a b) = skelToDescArr tbl b (skelToDesc tbl a)
skelToDesc tbl (SKBox b) = skelToDescBox (skelToDesc tbl b)
skelToDesc tbl (SKCoArr b) = skelToDescCoArr (skelToDesc tbl b)
skelToDesc tbl (SKCoArrR b) = skelToDescCoArrR (skelToDesc tbl b)
skelToDesc tbl (SKCon d args) = skelToDescCon tbl d args

-- | Wrap one erased slot binder around a descriptor.
wrapSlotDesc :: Slot -> SysTTyDesc -> SysTTyDesc
wrapSlotDesc (SEx _) r = TDBox r
wrapSlotDesc (SEq _) r = TDCoArr r
wrapSlotDesc (SEqR _) r = TDCoArrR r
wrapSlotDesc (SSizeOrd _ _ _ _) r = TDCoArr r
wrapSlotDesc (SField _ _) r = r
wrapSlotDesc (SPrimField _) r = r

-- | Wrap a result descriptor with the erased slot binders of an enum constructor telescope.
wrapSlotsDesc :: List Slot -> SysTTyDesc -> SysTTyDesc
wrapSlotsDesc [] r = r
wrapSlotsDesc (s : slots) r = wrapSlotDesc s (wrapSlotsDesc slots r)

-- | Wrap one slot of a single-field wrapper constructor telescope.
wrapOneFieldSlot :: Slot -> List Slot -> SysTTyDesc -> SysTTyDesc -> SysTTyDesc
wrapOneFieldSlot (SEx _) slots inner r = TDBox (wrapOneFieldDesc slots inner r)
wrapOneFieldSlot (SEq _) slots inner r = TDCoArr (wrapOneFieldDesc slots inner r)
wrapOneFieldSlot (SEqR _) slots inner r = TDCoArrR (wrapOneFieldDesc slots inner r)
wrapOneFieldSlot (SSizeOrd _ _ _ _) slots inner r = TDCoArr (wrapOneFieldDesc slots inner r)
wrapOneFieldSlot (SField _ _) slots inner r = TDArr inner (wrapSlotsDesc slots r)
wrapOneFieldSlot (SPrimField _) slots inner r = wrapOneFieldDesc slots inner r

-- | Wrap a result descriptor with erased slots and one 'SField' of descriptor @inner@.
wrapOneFieldDesc :: List Slot -> SysTTyDesc -> SysTTyDesc -> SysTTyDesc
wrapOneFieldDesc [] _ r = r
wrapOneFieldDesc (s : slots) inner r = wrapOneFieldSlot s slots inner r

--------------------------------------------------------------------------------
-- Layer-2 primitive-recursion variable modes
--------------------------------------------------------------------------------

{- | Per-binder usage discipline for the Layer-2 primitive-recursive 'Nat'
extension ('SystemTExtFragment').

  * 'VMNormal d': ordinary runtime variable of descriptor @d@.
  * 'VMIrrel': erased index or coercion binder (never referenced by 'EVar').
  * 'VMForbidden': recursive function binder @f@ inside the base branch (cannot
    be referenced anywhere).
  * 'VMRecResult d': recursive function binder @f@ inside the step branch
    (usable only in @EApp (EVar fIdx) (EVar mIdx)@ where @fIdx = Succ (Succ mIdx)@,
    returning descriptor @d@).
-}
data VarMode
    = VMNormal SysTTyDesc
    | VMIrrel
    | VMForbidden
    | VMRecResult SysTTyDesc
    deriving (Eq, Show)

-- | Map one variable mode to its aligned System T context type.
varModeToTTy :: VarMode -> TTy
varModeToTTy (VMNormal d) = descToTTy d
varModeToTTy VMIrrel = TNat
varModeToTTy VMForbidden = TNat
varModeToTTy (VMRecResult d) = descToTTy d

-- | Map a variable-mode context to its 1-to-1 de Bruijn-aligned System T context.
varModesToTTys :: List VarMode -> List TTy
varModesToTTys [] = []
varModesToTTys (m : ms) = varModeToTTy m : varModesToTTys ms

--------------------------------------------------------------------------------
-- Runtime RTerm helpers for adequacy
--------------------------------------------------------------------------------

-- | Shift a runtime term at cutoff @Zero@ exactly @n@ times.
shiftRTermN :: Nat -> RTerm -> RTerm
shiftRTermN Zero r = r
shiftRTermN (Succ n) r = shiftRTerm Zero (shiftRTermN n r)

-- | Close a runtime term at cutoff @c@ with a list of runtime values in binder order.
closeRAt :: Nat -> List RTerm -> RTerm -> RTerm
closeRAt _ [] r = r
closeRAt c (rx : rs) r = substRTerm c (shiftRTermN c rx) (closeRAt (Succ c) rs r)

-- | Close a runtime term at cutoff @Zero@.
closeR :: List RTerm -> RTerm -> RTerm
closeR rs r = closeRAt Zero rs r

-- | Canonical erased runtime Peano numeral for declaration @d@ (shifted by @Succ@ in 'RCon').
natToRCon :: Nat -> Nat -> RTerm
natToRCon d Zero = RCon (Succ d) Zero [] []
natToRCon d (Succ n) = RCon (Succ d) (Succ Zero) [TagTm] [natToRCon d n]

-- | Wrap one post-field erased binder for 'wrapFinishAlt'.
wrapFinishTag :: SlotTag -> Nat -> List SlotTag -> RTerm
wrapFinishTag TagTy k ord = RBox (wrapFinishAlt (Succ k) ord)
wrapFinishTag TagTyK k ord = RBox (wrapFinishAlt (Succ k) ord)
wrapFinishTag TagTyArr k ord = RBox (wrapFinishAlt (Succ k) ord)
wrapFinishTag TagCo k ord = RCoLam (wrapFinishAlt (Succ k) ord)
wrapFinishTag TagTm k ord = RLam (wrapFinishAlt (Succ k) ord)
wrapFinishTag TagPrim k ord = RLam (wrapFinishAlt (Succ k) ord)

-- | Build the post-field erased binder prefix for 'wrapUnwrapAlt', returning @RVar k@.
wrapFinishAlt :: Nat -> List SlotTag -> RTerm
wrapFinishAlt k [] = RVar k
wrapFinishAlt k (t : ord) = wrapFinishTag t k ord

-- | Wrap one pre-field or field binder for 'wrapUnwrapAlt'.
wrapUnwrapTag :: SlotTag -> List SlotTag -> RTerm
wrapUnwrapTag TagTy ord = RBox (wrapUnwrapAlt ord)
wrapUnwrapTag TagTyK ord = RBox (wrapUnwrapAlt ord)
wrapUnwrapTag TagTyArr ord = RBox (wrapUnwrapAlt ord)
wrapUnwrapTag TagCo ord = RCoLam (wrapUnwrapAlt ord)
wrapUnwrapTag TagTm ord = RLam (wrapFinishAlt Zero ord)
wrapUnwrapTag TagPrim ord = RLam (wrapUnwrapAlt ord)

-- | Deterministic runtime case alternative that extracts the single 'TagTm' field of a wrapper.
wrapUnwrapAlt :: List SlotTag -> RTerm
wrapUnwrapAlt [] = RAbsurd
wrapUnwrapAlt (t : ord) = wrapUnwrapTag t ord

-- | Deterministic runtime unwrapper @case r of MkWrap x -> x@ for 'TDWrap' adequacy.
unwrapR :: List SlotTag -> RTerm -> RTerm
unwrapR ord r = RCase r [wrapUnwrapAlt ord]
