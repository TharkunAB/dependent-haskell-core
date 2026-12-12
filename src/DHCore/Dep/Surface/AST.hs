{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Named-binder Surface Dependent Haskell abstract syntax tree.

This module defines a pure algebraic surface language over named identifiers
('Name'), declarations ('SDecl'), types and kinds ('STy', 'SKind'), coercions
('SCo', 'SRCo'), expressions ('SExpr'), and module telescopes ('SModule',
'SProgram'). All types and equality functions are purely algebraic with no
unboxed characters or typeclass dictionaries so GHC certifies 100% totality and
emits source tables cleanly.

See Note [Algebraic surface names] and Note [Zero-trust surface coercions].
-}
module DHCore.Dep.Surface.AST (
    -- * Algebraic identifiers
    Name (..),
    sameBin (..),
    eqBin (..),
    sameBinList (..),
    eqBinList (..),
    sameName (..),
    eqName (..),

    -- * Structured elaboration diagnostics
    SurfaceError (..),
    ElabResult (..),
    bindElab (..),

    -- * Surface kinds and declarations
    SKind (..),
    sKArr (..),
    SParam (..),
    SSlot (..),
    SCon (..),
    SFamilyPat (..),
    SFamilyRule (..),
    SDecl (..),

    -- * Surface types and coercions
    STy (..),
    sTConApp (..),
    SKCo (..),
    SCo (..),
    SRCo (..),
    SRArg (..),
    SSubMultCo (..),
    sCoTransList (..),

    -- * Surface expressions and pattern arms
    SConArg (..),
    SAlt (..),
    SAltR (..),
    SLitAlt (..),
    litAltKeys (..),
    SExpr (..),
    sEApps (..),
    sETApps (..),
    sCon (..),

    -- * Surface module telescopes and programs
    SDef (..),
    SModule (..),
    SProgram (..),
) where

import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), UnliftedRep (..))
import DHCore.Dep.Syntax (ExistsFlag (..), IntWidth, MatchFlag (..), RetVis (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Algebraic surface names]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'Name' stores a list of bijective base-2 code points ('Binary' from
"DHCore.Dep.Prim") instead of Haskell 'String' ('List Char'). Using 'Char'
introduces unboxed 'Char#' comparisons and 'Eq' dictionaries into kernel code,
which interferes with source-table synthesis and open type-level reduction.

Using 'List Binary' keeps every comparison purely algebraic and structurally
recursive (100% size-change terminating) while preserving a lossless bijection
with host 'String' names for @.ohs@ v4 export and diagnostics without an
external symbol table.
-}

{- Note [Zero-trust surface coercions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Surface coercions ('SCo', 'SRCo') mirror the nominal and representational
coercion language of "DHCore.Dep.Syntax" using named variables, datatypes, and
constructors. Nominal 'CoField' is omitted deliberately because Slice 9b-1
Step 5 replaces it with Pico's @build_kpush_co@.

Two ergonomic constructors ('SCoUnfold' and 'SCoEval') expand in
"DHCore.Dep.Surface.Resolve" into standard kernel coercions ('CoStep',
'CoCall', 'CoPro', 'CoTrans', 'CoSym', 'CoVar'). Neither adds any trust to the
TCB because "DHCore.Dep.Surface.Elaborate" checks every emitted coercion with
"DHCore.Dep.Check".
-}

-- | A surface identifier encoded as a list of bijective base-2 code points.
data Name = MkName (List Binary)
    deriving (Eq, Show)

-- | Boolean equality on bijective base-2 magnitudes.
sameBin :: Binary -> Binary -> Bool
sameBin BZero BZero = True
sameBin (B1 a) (B1 b) = sameBin a b
sameBin (B2 a) (B2 b) = sameBin a b
sameBin _ _ = False

-- | Propositional equality on bijective base-2 magnitudes.
eqBin :: foreach (a :: Binary) (b :: Binary) -> Maybe (a :~: b)
eqBin BZero BZero = Just Refl
eqBin (B1 a) (B1 b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqBin (B2 a) (B2 b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqBin _ _ = Nothing

-- | Boolean equality on lists of bijective base-2 code points.
sameBinList :: List Binary -> List Binary -> Bool
sameBinList [] [] = True
sameBinList (a : as) (b : bs) = case sameBin a b of
    True -> sameBinList as bs
    False -> False
sameBinList _ _ = False

-- | Propositional equality on lists of bijective base-2 code points.
eqBinList :: foreach (xs :: List Binary) (ys :: List Binary) -> Maybe (xs :~: ys)
eqBinList [] [] = Just Refl
eqBinList (a : as) (b : bs) = case eqBin a b of
    Just Refl -> case eqBinList as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqBinList _ _ = Nothing

-- | Boolean equality on surface names.
sameName :: Name -> Name -> Bool
sameName (MkName xs) (MkName ys) = sameBinList xs ys

-- | Propositional equality on surface names.
eqName :: foreach (a :: Name) (b :: Name) -> Maybe (a :~: b)
eqName (MkName xs) (MkName ys) = case eqBinList xs ys of
    Just Refl -> Just Refl
    Nothing -> Nothing

-- | Diagnostic produced when resolution or kernel checking rejects a surface program.
data SurfaceError
    = ErrDuplicateType Name
    | ErrDuplicateCon Name
    | ErrUnknownType Name
    | ErrUnknownCon Name
    | ErrUnknownVar Name
    | ErrNotDatatype Name
    | ErrNotNewtype Name
    | ErrNotFamily Name
    | ErrNotTransparent Name
    | ErrConArgMismatch Name
    | ErrAltMismatch Name
    | ErrDuplicateAlt Name
    | ErrMissingAlt Name
    | ErrBadCaseScrutTy
    | ErrNotVanillaCon Name
    | ErrAssumedNotAllowed Name
    | ErrIllFormedSig
    | ErrDefScopeFailed Name
    | ErrDefTypeFailed Name
    | ErrDefBodyFailed Name
    | ErrEntryScopeFailed
    | ErrEntryCheckFailed
    | ErrEntryTypeMismatch
    deriving (Eq, Show)

-- | Pure algebraic outcome of surface resolution or elaboration.
data ElabResult a
    = ElabErr SurfaceError
    | ElabOk a
    deriving (Eq, Show)

-- | Chain two surface resolution steps.
bindElab :: ElabResult a -> (a -> ElabResult b) -> ElabResult b
bindElab (ElabErr err) _ = ElabErr err
bindElab (ElabOk x) k = k x

-- | Surface kinds.
data SKind
    = -- | The kind of lifted types (@Type@).
      SKType
    | -- | The kind of unboxed primitive types at a machine representation.
      SKUnboxed UnliftedRep
    | -- | The kind of index terms of a given type.
      SKTy STy
    | -- | A dependent kind arrow with static matchability flag and named binder.
      SKFun MatchFlag Name SKind SKind
    | -- | A dependent kind arrow with arbitrary matchability type and named binder.
      SKFunTy STy Name SKind SKind
    | -- | A nominal coercion abstraction kind @KCoFun (c :: l ~ r) => k@.
      SKCoFun (Maybe Name) STy STy SKind
    deriving (Eq, Show)

-- | Non-dependent matchable kind arrow @k1 -> k2@.
sKArr :: SKind -> SKind -> SKind
sKArr k1 k2 = SKFun Matchable (MkName []) k1 k2

-- | One named parameter in a datatype or newtype declaration telescope.
data SParam = SParam Name SKind
    deriving (Eq, Show)

-- | One slot in a surface constructor telescope.
data SSlot
    = -- | An existential type binder.
      SSEx Name SKind
    | -- | A nominal equality constraint, optionally naming its coercion variable.
      SSEq (Maybe Name) STy STy
    | -- | A representational equality constraint.
      SSEqR STy STy
    | -- | An ordinary field with its multiplicity and type.
      SSField STy STy
    | -- | A named retained (@foreach@) field with its multiplicity in scope for later slots.
      SSRField STy Name STy
    | -- | A strict primitive field.
      SSPrimField PrimTy
    deriving (Eq, Show)

-- | A named algebraic constructor with its telescope of slots.
data SCon = SCon Name (List SSlot)
    deriving (Eq, Show)

-- | One linear pattern in a surface type-family equation.
data SFamilyPat
    = SFCapture
    | SFCon Name (List SFamilyPat)
    | SFPromoted Name (List SFamilyPat)
    deriving (Eq, Show)

{- | One equation of a surface type-family declaration.
The binder list names the capture placeholders from left to right.
-}
data SFamilyRule = SFamilyRule (List SParam) (List SFamilyPat) STy
    deriving (Eq, Show)

-- | A surface datatype, newtype, or type-family declaration.
data SDecl
    = -- | An algebraic datatype with parameter telescope and constructors.
      SDataDecl Name (List SParam) (List SCon)
    | -- | A newtype with parameter telescope, constructor name, and representation type.
      SNewDecl Name (List SParam) Name STy
    | -- | A saturated open or closed type family with parameter telescope and rules.
      SFamilyDecl Name (List SParam) FamilyMode (List SFamilyRule)
    deriving (Eq, Show)

-- | Surface types and term-in-type indices.
data STy
    = -- | A named type variable or retained term variable.
      STVar Name
    | -- | The primitive @Matchability@ type.
      STMatchability
    | -- | The primitive @Multiplicity@ kind-level sort.
      STMultiplicity
    | -- | Linear multiplicity @One :: Multiplicity@.
      STMultOne
    | -- | Unrestricted multiplicity @Many :: Multiplicity@.
      STMultMany
    | -- | Multiplicity product @MultMul p q :: Multiplicity@.
      STMultMul STy STy
    | -- | A named datatype or newtype constructor.
      STCon Name
    | -- | Curried type application.
      STApp STy STy
    | -- | Ordinary unmatchable unrestricted function arrow @a -> b@.
      STArr STy STy
    | -- | Matchable unrestricted function arrow @a ->M b@.
      STArrM STy STy
    | -- | Unrestricted function arrow with explicit matchability flag @a ->\@ mf b@.
      STArrFlag STy STy STy
    | -- | Unmatchable function arrow with explicit multiplicity @a %m -> b@.
      STArrMult STy STy STy
    | -- | Function arrow with explicit matchability flag and multiplicity @a %m ->\@ mf b@.
      STArrFlagMult STy STy STy STy
    | -- | Erased universal type @forall (x :: k). b@.
      STAll Name SKind STy
    | -- | Erased universal type with explicit matchability flag @forall [mf] (x :: k). b@.
      STAllFlag STy Name SKind STy
    | -- | Retained dependent unrestricted function type @foreach (x :: a) -> b@.
      STPi RetVis Name STy STy
    | -- | Retained dependent function type with explicit multiplicity @foreach (x %m :: a) -> b@.
      STPiMult RetVis STy Name STy STy
    | -- | Nominal coercion arrow @(c :: l ~ r) => b@.
      STCoArr (Maybe Name) STy STy STy
    | -- | Representational coercion arrow @(c :: l ~R r) => b@.
      STCoArrR (Maybe Name) STy STy STy
    | -- | Erased existential type @exists (x :: k). b@.
      STExists ExistsFlag Name SKind STy
    | -- | Saturated type-family application @fam F args@.
      STFam Name (List STy)
    | -- | Hidden existential witness @hidden e@.
      STHidden SExpr
    | -- | Coercion application in type position @tcapp f c@.
      STCApp STy SCo
    | -- | Promoted vanilla constructor @'C \@ts fs@.
      STPro Name (List STy) (List STy)
    | -- | Expression embedded as an index term (canonicalized via 'reflect').
      STTm SExpr
    | -- | Higher-kinded type cast.
      STCast STy SKCo
    | -- | Unboxed primitive type.
      STPrim PrimTy
    | STSolo STy
    deriving (Eq, Show)

-- | Surface kind coercions.
data SKCo
    = SKCoRefl SKind
    | SKCoSym SKCo
    | SKCoTrans SKCo SKCo
    | SKCoTy SCo
    | SKCoFunK SCo Name SKCo SKCo
    | SKCoCoFun (Maybe Name) SCo SCo SKCo
    | SKCoAllDom SRCo
    deriving (Eq, Show)

-- | Apply a named type constructor to a list of argument types.
sTConApp :: Name -> List STy -> STy
sTConApp conName args = applySTyArgs (STCon conName) args

applySTyArgs :: STy -> List STy -> STy
applySTyArgs f [] = f
applySTyArgs f (t : ts) = applySTyArgs (STApp f t) ts

-- | Surface nominal coercions. See Note [Zero-trust surface coercions].
data SCo
    = SCoVar Name
    | SCoRefl STy
    | SCoSym SCo
    | SCoTrans SCo SCo
    | SCoCon Name (List SCo)
    | SCoFamily Name Nat (List STy) (List STy)
    | SCoFamilyCong Name (List SCo)
    | SCoPro Name (List STy) (List SCo)
    | SCoApp SCo SCo
    | SCoCApp SCo SCo SCo
    | SCoAppL SCo
    | SCoAppR SCo
    | SCoNth Nat SCo
    | SCoStep SExpr SExpr
    | SCoCall SExpr (List SCo)
    | SCoFunExt Name STy STy SExpr
    | SCoCase SCo SCo (List SCo)
    | SCoCaseMult STy SCo SCo (List SCo)
    | SCoCaseR SCo SCo SCo SCo SCo (List SCo)
    | SCoCaseRMult STy SCo SCo SCo SCo SCo (List SCo)
    | SCoFieldR Nat Nat (List STy) (List SRArg) (List SExpr) SRCo
    | SCoCoArrL SRCo
    | SCoCoArrR SRCo
    | SCoKindDom SKCo
    | SCoMultMul SCo SCo
    | SCoSelMult SCo
    | SCoSelMultR SRCo
    | SCoArr SCo SCo
    | SCoArrFlag STy SCo SCo
    | SCoArrMult SCo SCo SCo
    | SCoArrFlagMult STy SCo SCo SCo
    | SCoAll Name SKind SCo
    | SCoAllFlag STy Name SKind SCo
    | SCoAllD SCo Name SKCo SCo
    | SCoExists ExistsFlag SCo
    | SCoPi RetVis Name STy SCo
    | SCoPiVis RetVis RetVis Name STy SCo
    | SCoPiMult RetVis RetVis STy Name STy SCo
    | SCoPiD RetVis Name SCo SCo
    | SCoPiDVis RetVis RetVis Name SCo SCo
    | SCoPiDMult RetVis RetVis SCo Name SCo SCo
    | SCoCoArr (Maybe Name) SCo SCo SCo
    | SCoPiDom SCo
    | SCoDom SCo
    | SCoCod SCo
    | SCoInst SCo SCo
    | SCoInstR SCo SCo
    | SCoCoInst SCo SCo SCo
    | SCoGRefl STy SCo
    | SCoGReflFun STy SKCo
    | SCoLam Name SCo SCo
    | SCoLamMult STy Name SCo SCo
    | SCoLamR RetVis RetVis Name SCo SCo
    | SCoLamRMult RetVis RetVis STy Name SCo SCo
    | SCoTLam Name SKCo SCo
    | SCoCoLam (Maybe Name) SCo SCo SCo
    | SCoFix Name SCo SCo
    | SCoLet Name SCo SCo SCo
    | SCoLetMult STy Name SCo SCo SCo
    | SCoAbsurd SCo SCo SCo
    | -- | Zero-trust unfolding of a transparent binding applied to term arguments.
      SCoUnfold Name (List SExpr)
    | -- | Zero-trust fuel-bounded reduction of an expression in a type.
      SCoEval Nat SExpr
    deriving (Eq, Show)

-- | Chain a list of surface coercions with 'SCoTrans'.
sCoTransList :: STy -> List SCo -> SCo
sCoTransList t [] = SCoRefl t
sCoTransList _ (c : []) = c
sCoTransList t (c : cs) = SCoTrans c (sCoTransList t cs)

-- | Surface representational coercions.
data SRCo
    = SRCoVar Name
    | SRCoRefl STy
    | SRCoPackPush STy STy SExpr SRCo
    | SRCoReplay STy STy SExpr SExpr
    | SRCoSym SRCo
    | SRCoTrans SRCo SRCo
    | SRCoSub SCo
    | SRCoNew Name (List STy)
    | SRCoCon Name (List SRArg)
    | SRCoApp SRCo SCo
    | SRCoArr SRCo SRCo
    | SRCoArrFlag STy SRCo SRCo
    | SRCoArrMult SCo SRCo SRCo
    | SRCoArrFlagMult STy SCo SRCo SRCo
    | SRCoAll Name SKind SRCo
    | SRCoAllFlag STy Name SKind SRCo
    | SRCoAllD SCo Name SKCo SRCo
    | SRCoExists ExistsFlag SRCo
    | SRCoPi RetVis Name STy SRCo
    | SRCoPiVis RetVis RetVis Name STy SRCo
    | SRCoPiMult RetVis RetVis STy Name STy SRCo
    | SRCoPiD RetVis RetVis Name SCo SRCo
    | SRCoPiDMult RetVis RetVis SCo Name SCo SRCo
    | SRCoDom SRCo
    | SRCoCod SRCo
    | SRCoInst SRCo STy
    | SRCoInstK SRCo STy
    | SRCoInstArr SRCo STy
    | SRCoPiDom SRCo
    | SRCoFunDom SRCo
    | SRCoSoloField SRCo
    | SRCoFunInst SRCo SExpr
    | SRCoInstR SRCo SExpr
    | SRCoCoInst SRCo SCo
    | SRCoRCoArrL SRCo
    | SRCoRCoArrR SRCo
    | SRCoRCoInst SRCo SRCo
    | SRCoField Nat Nat (List STy) (List SRArg) (List SExpr) SRCo
    deriving (Eq, Show)

-- | Role-tagged argument for 'SRCoCon'.
data SRArg
    = SRANom SCo
    | SRARep SRCo
    | SRAPhant STy STy
    deriving (Eq, Show)

-- | Directed surface sub-multiplicity witness (no symmetry constructor).
data SSubMultCo
    = SSMCoRefl STy
    | SSMCoOne STy STy STy STy
    | SSMCoArr STy STy SSubMultCo SSubMultCo
    | SSMCoAll STy Name SKind SSubMultCo
    | SSMCoPi RetVis STy Name STy SSubMultCo
    | SSMCoTrans SSubMultCo SSubMultCo
    deriving (Eq, Show)

-- | One telescope-ordered argument supplied to 'SECon'.
data SConArg
    = SArgTy STy
    | SArgCo SCo
    | SArgRCo SRCo
    | SArgTm SExpr
    deriving (Eq, Show)

-- | One named alternative of an ordinary pattern match ('SECase').
data SAlt = SAlt Name (List Name) SExpr
    deriving (Eq, Show)

-- | One named alternative of a retained dependent match ('SECaseR').
data SAltR = SAltR Name (List Name) Name SExpr
    deriving (Eq, Show)

-- | One literal alternative of a strict primitive case ('SECaseLit').
data SLitAlt = SLitAlt PrimLit Name SExpr
    deriving (Eq, Show)

-- | Extract the ordered literal keys from a list of surface literal alternatives.
litAltKeys :: List SLitAlt -> List PrimLit
litAltKeys [] = []
litAltKeys (SLitAlt lit _ _ : rest) = lit : litAltKeys rest

-- | Surface expressions.
data SExpr
    = SEVar Name
    | SEMatch MatchFlag
    | SEMultOne
    | SEMultMany
    | SEMultMul SExpr SExpr
    | SELam STy Name STy SExpr
    | SELamR RetVis STy Name STy SExpr
    | SEIntAdd IntWidth SExpr SExpr
    | SESolo SExpr
    | SECaseSolo SExpr SExpr
    | SEApp SExpr SExpr
    | SETLam Name SKind SExpr
    | SETApp SExpr STy
    | SECoLam (Maybe Name) STy STy SExpr
    | SECoLamR (Maybe Name) STy STy SExpr
    | SECoApp SExpr SCo
    | SECoAppR SExpr SRCo
    | SECast SExpr SCo
    | SECastR SExpr SRCo
    | SESubMult SExpr SSubMultCo
    | -- | Saturated algebraic constructor application in source telescope order.
      SECon Name (List STy) (List SConArg)
    | -- | Wrap an expression in a named newtype (by type or constructor name).
      SENewWrap Name (List STy) SExpr
    | -- | Unwrap a named newtype (by type or constructor name).
      SENewUnwrap Name (List STy) SExpr
    | -- | Ordinary case with scrutinee multiplicity, scrutinee type annotation, result type, and named branches.
      SECase STy SExpr STy STy (List SAlt)
    | -- | Retained dependent case with scrutinee multiplicity, scrutinee type annotation, result type, and named branches.
      SECaseR STy SExpr STy STy (List SAltR)
    | -- | Positional Core case with optional datatype hint, scrutinee multiplicity, result type, and raw branch expressions.
      SECaseRaw (Maybe Name) STy SExpr STy (List SExpr)
    | -- | Positional Core retained case with optional datatype hint, scrutinee multiplicity, index, scrutinee, refinement, result type, and raw branches.
      SECaseRRaw (Maybe Name) STy STy SExpr SCo STy (List SExpr)
    | -- | Strict elimination of @Matchability@.
      SECaseMatch SExpr STy SExpr SExpr
    | -- | Strict primitive literal case with named binder per arm and default branch.
      SECaseLit SExpr STy (List SLitAlt) Name SExpr
    | SELet STy Name STy SExpr SExpr
    | SEFix Name STy SExpr
    | SEPack STy STy SExpr
    | SEUnpack STy Name Name STy SExpr STy SExpr
    | -- | Open a visible package: multiplicity, witness binder, payload binder, schema, witness type, payload, and body.
      SEUnpackPack STy Name Name STy STy SExpr SExpr
    | -- | Unpack and scrutinize a package: witness binder, schema, package, result type, and raw arms.
      SEUnpackCase Name STy SExpr STy (List SExpr)
    | -- | Unpack two nested packages and scrutinize: outer witness, inner witness, schema, package, result type, and raw arms.
      SEUnpackNested Name Name STy SExpr STy (List SExpr)
    | -- | Private field demand on a package occurrence.
      SEPrivateField STy SExpr SExpr
    | -- | Observed package case: witness binder, original-field binder, schema, original, current, result type, and raw arms.
      SEObservedCase Name Name STy SExpr SExpr STy (List SExpr)
    | -- | Observed field demand on a package occurrence with terminal witness.
      SEObservedField STy SExpr SExpr
    | SEAbsurd STy SCo
    | SELit PrimLit
    deriving (Eq, Show)

-- | Left-associated term application.
sEApps :: SExpr -> List SExpr -> SExpr
sEApps f [] = f
sEApps f (e : es) = sEApps (SEApp f e) es

-- | Left-associated type application.
sETApps :: SExpr -> List STy -> SExpr
sETApps f [] = f
sETApps f (t : ts) = sETApps (SETApp f t) ts

-- | Construct a vanilla algebraic constructor application from term arguments.
sCon :: Name -> List STy -> List SExpr -> SExpr
sCon conName ts es = SECon conName ts (mapArgTm es)

mapArgTm :: List SExpr -> List SConArg
mapArgTm [] = []
mapArgTm (e : es) = SArgTm e : mapArgTm es

-- | One top-level definition in a surface module telescope.
data SDef
    = -- | Opaque verified definition: downstream terms see its type only.
      SDefOpaque Name STy SExpr
    | -- | Transparent verified definition: binds value name and nominal equation @val ~ body@.
      SDefTransparent Name Name STy SExpr
    | -- | Explicit assumed declaration (disallowed in complete module elaboration).
      SDefAssumed Name STy
    deriving (Eq, Show)

-- | A surface module: declarations followed by a telescope of top-level definitions.
data SModule = SModule (List SDecl) (List SDef)
    deriving (Eq, Show)

-- | A closed surface program: declarations, top-level definitions, and entry expression.
data SProgram = SProgram (List SDecl) (List SDef) SExpr
    deriving (Eq, Show)
