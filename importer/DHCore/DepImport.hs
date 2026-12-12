{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Translate the Core of a @-XDependentTypes@ module into the syntax of the
second kernel.

See Note [The dependent Core subset of the importer].
-}
module DHCore.DepImport (
    ExtEnv (..),
    emptyExtEnv,
    UpstreamBinding (..),
    UpstreamEnv (..),
    emptyUpstreamEnv,
    Imported (..),
    Binding (..),
    CheckImportResult (..),
    importBinds,
    importBindsWithExt,
    importBindsFor,
    importBindsForFamilies,
    importBindsForFamiliesNamed,
    importBindsForCheck,
    importBindsForCheckNamed,
    targetIntWidth,
    importBindsForCheckWithUpstream,
    importBindsForCheckWithUpstreamNamed,
) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, forM, forM_, guard, unless, when, zipWithM, zipWithM_)
import DHCore.Dep.Check (TyHeadOf (..), apartDec, tyHeadOf, typeRetKindDec)
import qualified DHCore.Dep.Check as Kernel
import DHCore.Dep.Family.Equation (FamilyRule (..), consistentRules, patternArgs)
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Fresh (freshFlagE, freshFlagEs, freshFlagK, freshFlagTy)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Prim (PrimLit (LUnit), PrimTy (..), UnliftedRep (..))
import DHCore.Dep.Prim.IntResult (boxIntResult, unboxIntResult)
import DHCore.Dep.Prim.SoloResult (delaySoloResult, forceSoloResult, soloResultThunkTy)
import DHCore.Dep.Prim.UnitResult (consumeUnitResult, unitSoloCase)
import DHCore.Dep.PrimCase (validKeys)
import DHCore.Dep.Retained (mkRetFun, sameRetVis)
import DHCore.Dep.ScopedSelector (Certificate (..), certifySelector)
import DHCore.Dep.ScopedSelector.Call (Prefixes (..), prefixes)
import DHCore.Dep.Sig (caseFieldMult, composeRole, envTysFrom, galtTy, nominalParams, revRoles, rolesOf, slotOrder)
import DHCore.Dep.Syntax (Arg (..), Co (..), ConSpine (..), ExistsFlag (..), Expr (..), IntWidth (..), KCo (..), Kind (..), MatchFlag (..), RArg (..), RCo (..), RetVis (..), SizeOrdEv (..), SizeOrdRel (..), SizeSort (..), SizeSubEv (..), SlotTag (..), SubMultCo (..), TermMode (..), Ty (..), adjustAllBody, adjustFunBody, castKindVar, instCo, instKind, instRCo, instTm, instTy, reflect, revTys, shiftArgs, shiftCo, shiftE, shiftEs, shiftKCo, shiftKind, shiftRArg, shiftRCo, shiftTy, substE, substEs, substParams, substParamsD, substParamsList, substTy, tConApp, tConSpine, termRepl, typeRepl, unmatchableTy, unreflect)
import qualified DHCore.Dep.Syntax as Syn (tyArgs)
import DHCore.Dep.Typing (Con (..), Decl (..), Eqn (..), Sig, Slot (..), rigidHead)
import qualified DHCore.Dep.Typing as D
import qualified DHCore.DepImport.Family as Fam
import DHCore.DepStep (stepExpr)
import DHCoreHost.OHS (DeclKey (..), GlobalKey (..), ModuleName, encodeNamedKind)
import DHCoreHost.Prim (bigNatLit, charLit, doubleBits, floatBits, intLit, wordLit)
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.IntMap.Strict as IntMap
import Data.List (elemIndex, find, findIndex, genericLength, intercalate, isPrefixOf, mapAccumL, nub, partition, sort, stripPrefix)
import qualified Data.Map.Lazy as LazyMap
import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes, fromMaybe, isJust, isNothing, listToMaybe)
import Data.Nat.Dependent (Nat (..), natToInt)
import qualified Data.Set as Set
import GHC.Arr (Array, listArray, (!))
import GHC.Builtin.KnownKeys (multMulTyConKey)
import GHC.Builtin.WiredIn.Prim (byteArrayPrimTyCon, charPrimTyCon, doublePrimTyCon, floatPrimTyCon, intPrimTy, intPrimTyCon, tYPETyCon, wordPrimTyCon)
import qualified GHC.Builtin.WiredIn.Size as Size
import GHC.Builtin.WiredIn.Types (boolTy, charPrimLitTyCon, doubleRepDataConTy, eqDataCon, eqTyCon, falseDataCon, floatRepDataConTy, intDataCon, intRepDataConTy, intTy, liftedRepTy, liftedTypeKind, manyDataCon, manyDataConTy, matchabilityTy, matchabilityTyCon, matchableDataCon, multiplicityTyCon, oneDataCon, trueDataCon, tupleDataCon, tupleTyCon, unboxedUnitDataCon, unboxedUnitTy, unliftedRepTy, unmatchableDataCon, wordDataCon, wordRepDataConTy, wordTy)
import qualified GHC.Core as Core
import GHC.Builtin.PrimOps (PrimOp (IntAddOp))
import GHC.Builtin.PrimOps.Ids (primOpId)
import GHC.Core.Class (Class, classAllSelIds, classTyCon)
import GHC.Core.Coercion (classAppCongRule, coVarTypes, coercionKind, coercionRole, existsCoRule, isReflCo, matchableAppProjectionRule, ordinaryAppProjection_maybe, setNominalRole_maybe)
import GHC.Core.Coercion.Axiom (CoAxBranch, CoAxiom (co_ax_tc), CoAxiomRule (BranchedAxiom, BuiltInRule, UnbranchedAxiom), cab_eta_tvs, coAxiomName, coAxiomRole, coAxBranchCoVars, coAxBranchLHS, coAxBranchRHS, coAxBranchRoles, coAxBranchTyVars, matchableProjectionDirection)
import GHC.Core.DataCon (ConTeleBndr (..), DataCon, EqSpec, HsImplBang (..), dataConExTyCoVars, dataConFullSig, dataConGadtProof_maybe, dataConHasTrailingContext, dataConImplBangs, dataConOrigArgTys, dataConRepArgBinders, dataConRepArgTys, dataConRepArity, dataConRepFieldCounts, dataConRepStrictness, dataConRetainedResultProofs, dataConSourceArity, dataConTag, dataConTeleBndrs, dataConTyCon, dataConUnivTyVars, dataConUserTyVars, dataConWorkId, dataConWrapId_maybe, eqSpecTyVar, eqSpecType, isMarkedStrict, isUnpacked, isVanillaDataCon)
import GHC.Core.FVs (exprFreeVars, exprSomeFreeVars, exprsFreeVars)
import GHC.Core.Opt.Arity (pushCoArgs)
import GHC.Core.Predicate (getEqPredTys_maybe)
import GHC.Core.SimpleOpt (defaultSimpleOpts, simpleOptExpr)
import qualified GHC.Core.Subst as CoreSubst
import GHC.Core.TyCo.Compare (eqType, eqTypeIgnoringMultiplicity, eqTypes)
import GHC.Core.TyCo.FVs (tyCoVarsOfCo, tyCoVarsOfType, tyConsOfType)
import qualified GHC.Core.TyCo.Rep as R
import qualified GHC.Core.TyCo.Subst as TySubst
import GHC.Core.TyCon (FamTyConFlav (ClosedTypeFamilyTyCon, OpenTypeFamilyTyCon), TyCon, famTyConFlav_maybe, isAlgTyCon, isClassTyCon, isCoinductiveTyCon, isNewTyCon, isPromotedDataCon_maybe, isTypeDataTyCon, isTypeFamilyTyCon, isUnaryClassTyCon, newTyConCo_maybe, tyConBinders, tyConDataCons, tyConKind, tyConName, tyConResKind, tyConRoles, tyConTyVars)
import GHC.Core.Type (chooseFunTyFlag, coreFullView, coreView, isConstraintLikeKind, isLiftedTypeKind, isManyTy, isMultiplicityTy, isNativeClassDictionaryId, isNativeIndexDomainConversion, isNativeOpaqueValueId, isOneTy, isTYPEorCONSTRAINT, kindRep_maybe, mkTyConApp, newTyConInstRhs, splitAppTys, splitForAllTyCoVars, splitTyConApp_maybe, tcIsLiftedTypeKind, typeKind)
import GHC.Core.Utils (applyTypeToArgHoles, exprType, mkCastMCo)
import GHC.Data.FastString (fsLit)
import GHC.Data.Pair (Pair (..))
import GHC.Float (castDoubleToWord64, castFloatToWord32)
import GHC.Platform (Platform, PlatformWordSize (..), platformMaxInt, platformMaxWord, platformMinInt, platformWordSize)
import GHC.Types.Basic (Boxity (..), CbvMark (MarkedCbv), LeftOrRight (..), isDeadOcc, isMarkedCbv)
import GHC.Types.Id (Id, idArity, idCbvMarks_maybe, idJoinArity, idName, idOccInfo, idType, isClassOpId_maybe, isDataConId_maybe, isDataConWorkId_maybe, isDataConWrapId_maybe, isJoinId, isWithheldBodyId, mkSysLocal, realIdUnfolding, setIdType, sourceTableId_maybe, uninterpTableId_maybe, zapJoinId)
import GHC.Types.Literal (LitNumType (..), Literal (..))
import GHC.Types.Literal.Floating (LitFloatingType (..), litFloatingToHostDouble, litFloatingToHostFloat)
import GHC.Types.Name (Name, getOccString, isWiredIn, nameModule_maybe)
import GHC.Types.Tickish (CoreTickish, GenTickish (Breakpoint), tickishHasSoftScope)
import GHC.Types.Unique (getUnique, hasKey)
import GHC.Types.Unique.Set (nonDetEltsUniqSet)
import GHC.Types.Var (Var, VarBndr (..), isCoVar, isGlobalId, isId, isLocalId, isTyVar, tyVarKind, varName, varType)
import qualified GHC.Types.Var as Var
import GHC.Types.Var.Env (mkInScopeSet)
import GHC.Types.Var.Set (elemVarSet, isEmptyVarSet)
import GHC.Unit.Module (Module, moduleName, moduleNameString, moduleStableString, moduleUnit)
import GHC.Utils.Outputable (Outputable, ppr, showSDocUnsafe)

{- Note [The dependent Core subset of the importer]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The importer reads the Core of a @-XDependentTypes@ module and translates
each top-level binding into the syntax of the second kernel. It is not part
of the trusted base: the kernel checks its output, and the driver compares
the kernel type of each binding with the type that GHC gives the binder.

Supported:
  * types: type variables of kind 'Type' or of any type @a@ of kind 'Type'
    ('KTy'), function arrows, @forall@ over such variables, 'R.DepFunTy'
    (retained functions over a type of kind 'Type' with required, specified,
    or inferred binders), 'R.TermVarTy', applications of
    algebraic datatypes, newtypes, and type-class dictionaries (both
    multi-method @DataTyCon@ and single-method @UnaryClassTyCon@ dictionaries,
    kind-polymorphic datatypes such as @Data.Type.Equality.:~:@, @Is@,
    @Thin@, @Lookup@, and wired-in boxed equality @(~)@ natively, with
    selective monomorphisation only when a parameter is instantiated to a
    closed @Type@-returning kind), and promoted vanilla constructors
    (including parameterized datatypes such as @List a@ and @Maybe a@);
  * coercions: nominal coercions (reflexivity, coherence 'R.GRefl' with a
    nominal kind coercion, symmetry, transitivity, coercion variables,
    'R.SelCo' at nominal role for type constructors, promoted constructors,
    and arrows, congruence under arrows, @forall@, 'R.DepFunCo' (reflexive
    and non-reflexive domain), datatypes, newtypes, promoted constructors,
    or calls of functions with source tables or retained function variables,
    universal instantiation 'R.InstCo' (arbitrary nominal argument coercions and
    nominal coercion-binder instantiation; reflexive-only at representational role), and
    source-table axioms with reflexive arguments) and representational
    coercions (reflexivity, symmetry, transitivity, 'R.SubCo', newtype
    axioms including eta-reduced axioms under 'R.AppCo', congruence under
    arrows, @forall@, 'R.DepFunCo' (reflexive and non-reflexive domain),
    and type constructors at their GHC roles, including phantom 'R.UnivCo'
    at phantom parameters, sub-multiplicity casts, and arrow and universal
    decomposition);
  * expressions: the forms of the first importer, nominal casts ('ECast')
    and representational casts ('ECastR'), newtype constructors, type-class
    dictionary constructors, selectors (@ClassOpId@ for methods, superclasses,
    and nominal equality superclasses including @eq_sel@), and @DFun@
    instances, boxed equality introduction (@Eq#@), constrained GADT/existential
    @theta@ dictionaries and nominal equalities, coercion lambdas and
    applications, and retained matches on any vanilla algebraic datatype. A
    retained match is a @case@ whose alternatives bind a trailing coercion
    variable @scrut ~# C \@ts fields@ (Note [Branch-Local Refinement
    Coercions] in docs/dependent-haskell/CORE.md of the fork).

A lambda binder is retained ('ELamR') when GHC gives the lambda a
'R.DepFunTy' type, so the kernel type of a binding is the GHC type, without
a canonicalisation. As in Pico, a retained function binds a term of any
type of kind 'Type', and any expression of any type of kind 'Type' can occur
in a type. An ordinary binder can occur in the types of its body (the kernel
checks that the type of the body does not mention it). The scrutinee of a
retained match can be any expression of a vanilla algebraic datatype. The
call of a function @f@ of the module in a type (the source-table family
@T:f@, or 'R.TermAppTy') becomes the type form ('reflect') of the call. A
retained match gets the type form of its scrutinee as its index, and the
reflexive coercion. Declaration parameter kinds, existential slot kinds,
constructor equations, retained and ordinary constructor field types, and
newtype representations can depend on earlier binders in the telescope and
contain arbitrary scoped expressions ('TTm', slice 8c). Saturated open and
closed families have lifted results and nominal arguments. Open equations
must have disjoint constructor patterns. A closed branch needs a rigid
mismatch with every earlier branch. Unsaturated promoted constructors, constructor fields of unlifted
type, primitive operations and literals other than @Int#@, @Char#@, @Word#@, @Float#@ and @Double#@
are outside the subset. The importer supports scoped dictionary selection and
homogeneous representational evidence binders. Other excluded forms include
openings that use a binder of an opaque existential package, a type
variable of kind 'Type' in a call, and non-phantom 'R.UnivCo' coercions.
An erased type
variable can occur in an expression in a type: the kernel checks such an
expression in @Rel(Γ)@ (Note [Relevance in types] in "DHCore.Dep.Typing").
-}

{- Note [Functions with source tables]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The fork gives a top-level function @f@ that it certifies a source-table
family @T:f@ with an axiom @D:T:f@ ('sourceTableId_maybe'). Eisenberg's
thesis, section 8.1.2, supports type families "via compilation into those
more primitive forms" (lambda and case), and Pico has no axioms (section
8.1.3). So the importer does not use the family or its equations. Each
reference to @f@, in an expression or as @T:f@ in a type, becomes the
definition of @f@: its right-hand side, under 'EFix' when @f@ is recursive,
translated in the scope of the reference ('inlineDef'). The binder of @f@
is 'BDef' in the scope, so that the de Bruijn indices of the kernel context
stay the same.

The term and the type references of @f@ translate the same way, so the type
form of a call in an expression is the translation of the family
application in its GHC type. A recursive reference inside the definition is
the 'EFix' binder, and the fix step replaces it with the same 'EFix', so the
reduct of a call has the same calls as the right-hand side of an equation
(Note [Axioms as reductions]).

A group of mutually recursive functions is outside the subset.
-}

{- Note [Axioms as reductions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An instance @D:T:f[i] <ts>@ of an axiom relates two types of the kernel,
the translations of the two sides of its kind. The importer finds a common
reduct of the two types ('joinTys'): it steps the expressions of 'TTm' at
the positions of the congruences ('stepTy', with the step of the kernel
'stepExpr'), at most 'fuel' steps from each side. The coercion is the chain
of 'CoStep' coercions from one side, then the symmetric chain from the
other side. The kernel checks each step, so the importer and the fork are
not trusted: the kernel derives each equation that the program uses from
the definition of the function. When no common reduct is found within the
fuel, or an argument of the axiom is not reflexive, the binding is outside
the subset.

The step needs the signature only for the datatypes that occur in the
expression. The importer registers a datatype before it translates an
expression that mentions it, so the signature so far ('currentSig') is
enough.
-}

-- | Imported identifiers and source-table families loaded from GHC's HPT and EPS.
data ExtEnv = ExtEnv
    { extIds :: Map.Map Name Id
    , extSourceTcs :: Map.Map Name Id
    }

-- | Empty external environment (no cross-module unfoldings).
emptyExtEnv :: ExtEnv
emptyExtEnv = ExtEnv Map.empty Map.empty

-- | One non-skipped upstream binding from a linked @.ohs@ module.
data UpstreamBinding = UpstreamBinding
    { ubModule :: !String
    , ubName :: !String
    , ubKey :: !GlobalKey
    , ubTransparent :: !Bool
    , ubAssumed :: !Bool
    , ubType :: !Ty
    , ubBody :: !(Maybe Expr)
    }

-- | Linked upstream signature, declaration keys, and ordered bindings for @--dep@ export.
data UpstreamEnv = UpstreamEnv
    { ueSig :: !Sig
    , ueDeclKeys :: !(IntMap.IntMap DeclKey)
    , ueBindings :: ![UpstreamBinding]
    }

-- | Empty upstream @.ohs@ environment.
emptyUpstreamEnv :: UpstreamEnv
emptyUpstreamEnv = UpstreamEnv [] IntMap.empty []

{- | The leading parameter of a specialized declaration.
See Note [Form A declarations over slots] for top-level values and
Note [Retained Sigma specialization] for lexical arguments.
-}
data DeclSlot
    = DeclSlotId !Id !ModuleName !String
    | DeclSlotUp !ModuleName !String !Ty
    | DeclSlotType !Var !R.Type

-- | The canonical key of a top-level value slot.
declSlotKey :: DeclSlot -> Maybe (ModuleName, String)
declSlotKey (DeclSlotId _ m occ) = Just (m, occ)
declSlotKey (DeclSlotUp m occ _) = Just (m, occ)
declSlotKey DeclSlotType{} = Nothing

-- | Binder representing a declaration slot inside a declaration telescope.
declSlotBnd :: DeclSlot -> Bnd
declSlotBnd (DeclSlotId v _ _) = BVar v
declSlotBnd (DeclSlotUp m occ ty) = BUpSlot m occ ty
declSlotBnd (DeclSlotType v _) = BVar v

-- | The state of the importer, as in "DHCore.Import", keyed by canonical 'DeclKey'.
data St = St
    { stModuleName :: !ModuleName
    , stIndex :: Map.Map DeclKey Int
    , stDeclKeys :: IntMap.IntMap DeclKey
    , stDecls :: Map.Map Int Decl
    , stNext :: Int
    , stCurrentOwner :: !String
    , stExternalGroups :: Map.Map Module (Map.Map Name [(Id, Core.CoreExpr)])
    , stExternalMembers :: Map.Map Name Expr
    , stSharedDefs :: Map.Map Name SharedDef
    , stSharedGroups :: Map.Map Name SharedDef
    , stSharedFailed :: Set.Set Name
    , stExtProofGroups :: Map.Map Name ExtProofGroup
    , stExtProofFailed :: Set.Set Name
    , stExtProofReach :: Map.Map Name [Id]
    , stProxyDecl :: Maybe Int
    , stFamily :: Fam.FamilyEnv
    , stFamilyNormalizations :: !(Set.Set String)
    , stExt :: ExtEnv
    , stLocalDefs :: Map.Map Name (Id, Core.CoreExpr, Bool)
    , stLocalSourceTcs :: Map.Map Name Id
    , stSeen :: [Name]
    , stLiteralBounds :: LiteralBounds
    , stPinnedDefs :: Set.Set Name
    {- ^ The source-table functions that stay 'BDef' rows. See Note
    [Transparent source-table rows].
    -}
    , stInType :: !Bool
    {- ^ Whether the current translation is inside a type, kind, or coercion.
    See Note [Withheld bodies].
    -}
    , stExtWithheld :: Map.Map Name Bool
    {- ^ Memoized reachability from an external identifier to a withheld or
    uninterpreted identifier through interface unfoldings. See Note
    [Withheld bodies].
    -}
    , stTopEnv :: [Bnd]
    {- ^ Top-level binder environment at the current upstream row or binding
    group. See Note [Form A declarations over slots].
    -}
    , stDeclSlots :: IntMap.IntMap [DeclSlot]
    {- ^ Leading 'KTy' value-slot parameters of each translated or seeded
    declaration index. See Note [Form A declarations over slots].
    -}
    }

{- Note [Sharing closed source-table definitions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Source-table functions often form mutually recursive groups or non-recursive
wrappers that call a recursive group in many branches. Inlining each call site
duplicates the full group in every branch, type annotation, and 'CoStep'
reduction.

Two importer transformations prevent this duplication without changing the
kernel:

  1. Compact closed definitions. Each closed local or imported definition
     shares its closed helper dependencies once through curried
     'ELamR Specified' beta-applications. Synthetic recursive-group tuple
     declarations parameterize over closed helper tables that occur in member
     types, which keeps 'Sig' small.

  2. Flat per-binding sharing wrappers. A binding wraps its body in a flat
     prefix of 'ELamR Specified' binders and definitional 'ECoLam' equalities,
     and applies the closed definitions and 'CoRefl' proofs outside the entire
     prefix. Keeping all binders inside and all applications outside avoids
     forcing kind substitutions across nested layers. Inside the body, each
     source-table equation unfolds through the in-scope 'CoVar' equalities and
     'CoCall' without copying 'EFix' tables or checking sibling methods.
-}

{- Note [Flat definitional sharing wrappers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Recursive source-table functions and mutually recursive groups can appear many
times inside a binding type, term, or coercion. Inlining a full fixed-point
tuple at each use creates large terms and forces the kernel to check the same
group many times.

To share one definition across a binding without changing the kernel:

1. Cache zero-parameter computational mutually recursive groups
   ('SKGroupTuple') and closed single-recursive or non-recursive helpers
   that depend on them ('SKSingleRec', 'SKNonRec') in 'stSharedDefs' and
   'stSharedGroups'. Store each group's open methods separately from its
   fixed-point combinator ('mkGroupCombinator').
2. Wrap each eligible binding in a flat prefix of retained lambdas and
   definitional coercion binders ('ELamR Specified' and 'ECoLam'), applied
   once on the outside to the closed definitions and 'CoRefl'. Keep the
   prefix flat so kernel application does not nest substitutions across
   dependent layers.
3. Prove each required group fixed-point equality (Stage 2a) and recursive
   unfolding equality (Stage 2b) once in the wrapper prefix as a flat
   'ECoLam' ('BSharedUnfold'). Source-table axiom steps ('unfoldSharedAxiom')
   then cite that 'CoVar' instead of re-embedding the fixed-point definition.
4. When a binding refers to an earlier variable bound outside the wrapper
   whose type mentions shared helpers, cast that variable with 'bridgeEnvVar'
   and 'trTyBridge' using nominal coercions proved from the wrapper equalities.

Every coercion step is a standard kernel 'Co' term checked by the unchanged
kernel.
-}

-- | Cached metadata for a closed recursive group.
data SharedGroup = SharedGroup
    { sgKey :: Name
    , sgDecl :: Int
    , sgTypeDeps :: [Name]
    , sgBodyDeps :: [Name]
    , sgIds :: [Id]
    , sgParamTys :: [Ty]
    , sgOpenMethods :: [(Expr, [Int])]
    }

-- | Shape of a closed definition cached for sharing and definitional unfolding.
data SharedKind
    = SKNonRec Expr
    | SKSingleRec Expr Expr
    | SKGroupTuple SharedGroup
    | SKGroupMember SharedGroup Int

-- | A closed top-level or imported definition cached in 'St'.
data SharedDef = SharedDef
    { sdKey :: Name
    , sdId :: Id
    , sdTy :: Ty
    , sdDeps :: [Name]
    , sdClosed :: Expr
    , sdKind :: SharedKind
    }

{- | A closed imported mutually recursive group that uses axioms or type-level
helper dependencies, parameterized over its shared helper dependencies.
See Note [Sharing imported proof groups].
-}
data ExtProofGroup = ExtProofGroup
    { epgKey :: Name
    , epgDecl :: Int
    , epgTypeDeps :: [SharedDef]
    , epgIds :: [Id]
    , epgParamTys :: [Ty]
    , epgClosed :: Expr
    }

-- | Recipe for unfolding a shared recursive function or group from flat 'ECoLam' binders in scope.
data SharedEqRecipe
    = EqSingleRec
        { eqName :: Name
        , eqTy :: Ty
        , eqClosed :: Expr
        , eqOpenLvl :: Int
        , eqOpenEqLvl :: Int
        , eqOpenLam :: Expr
        , eqOpenDepLvls :: [Either Expr Int]
        , eqOpenDefAtVars :: Expr
        , eqFixDefAtVars :: Expr
        }
    | EqGroup
        { eqGroupIds :: [Id]
        , eqGroupTys :: [Ty]
        , eqGroupDecl :: Int
        , eqGroupClosed :: Expr
        , eqGroupDepTys :: [Ty]
        , eqGroupMLvls :: [(Int, Int, Expr, [Int])]
        , eqGroupFLvls :: [(Int, Int)]
        , eqGroupDefAtVars :: Expr
        , eqGroupDepVarsAtG :: [Expr]
        , eqGroupDepLvls :: [Either Expr Int]
        }
    | EqGroupMember
        { eqMemName :: Name
        , eqMemTy :: Ty
        , eqMemGroupDecl :: Int
        , eqMemGroupLvl :: Int
        , eqMemGroupTys :: [Ty]
        , eqMemIndex :: Int
        , eqMemClosed :: Expr
        }

-- | Ranges of machine literals on the target.
data LiteralBounds = LiteralBounds
    { minSigned :: Integer
    , maxSigned :: Integer
    , maxUnsigned :: Integer
    , nativeIntWidth :: Maybe IntWidth
    }

-- | Extract a module name from a GHC 'Name', falling back to the current module.
nameModOf :: ModuleName -> Name -> ModuleName
nameModOf fallback nm = case nameModule_maybe nm of
    Just m -> moduleNameString (moduleName m)
    Nothing -> fallback

-- | Allocate a declaration under a canonical 'DeclKey', disambiguating only on collision.
allocDeclWithKey :: DeclKey -> Decl -> M Int
allocDeclWithKey key0 decl = M $ \s ->
    let key = pickUnique s key0
        i = stNext s
     in Right
            ( i
            , s
                { stIndex = Map.insert key i (stIndex s)
                , stDeclKeys = IntMap.insert i key (stDeclKeys s)
                , stDecls = Map.insert i decl (stDecls s)
                , stNext = i + 1
                }
            )
  where
    pickUnique s k
        | not (Map.member k (stIndex s)) = k
        | otherwise =
            let base = case k of
                    DKSynth _ tag -> tag
                    DKGroup m occs -> "group:" ++ m ++ ":" ++ intercalate "+" occs
                    DKTyCon m occ _ -> "tycon:" ++ m ++ ":" ++ occ
                    DKProxy -> "proxy"
             in head
                    [ cand
                    | n <- [1 :: Int ..]
                    , let cand = DKSynth (stModuleName s) (base ++ "#" ++ show n)
                    , not (Map.member cand (stIndex s))
                    ]

-- | Allocate a synthetic declaration scoped to the current module.
allocSynthDecl :: String -> Decl -> M Int
allocSynthDecl tag decl = do
    curMod <- M (\s -> Right (stModuleName s, s))
    allocDeclWithKey (DKSynth curMod tag) decl

-- | Reuse an existing declaration if its key and body match, otherwise allocate.
reuseOrAllocDecl :: DeclKey -> Decl -> M Int
reuseOrAllocDecl key decl = do
    existing <- M (\s -> Right (Map.lookup key (stIndex s) >>= \i -> (,) i <$> Map.lookup i (stDecls s), s))
    case existing of
        Just (i, d) | d == decl -> pure i
        _ -> allocDeclWithKey key decl

-- | Guard against cyclic external unfolding expansion.
withSeen :: Name -> M a -> M a
withSeen nm action = do
    seen <- M (\s -> Right (stSeen s, s))
    when (nm `elem` seen) $ failM ("cyclic imported unfolding: " ++ pp nm)
    M (\s -> Right ((), s{stSeen = nm : seen}))
    res <- action
    M (\s -> Right ((), s{stSeen = seen}))
    pure res

{- Note [Withheld bodies]
~~~~~~~~~~~~~~~~~~~~~~~~~
In the fork, a module with -XDependentTypes exports a function body only when
its export list names @f (..)@. For every other exported function, the fork's
@withholdSourceBodies@ acts in two different ways:

  1. A function with a source table (@SourceTableId@) gets an empty equation
     list on @T:f@ in the interface, but the interface keeps the axiom
     @D:T:f@. At -O2, GHC can inline an exposed unfolding from the defining
     module into a client, and the Lint-clean client Core then casts by
     @D:T:f@. Keeping a transparent row for every source-table function is
     therefore faithful to Core: the transparent row is the kernel form of
     @D:T:f@. Source-level withholding has no Core form for such a function.

  2. A function without a source table gets @WithheldBodyId@ or
     @UninterpTableId _ _ True@ ('isWithheldBodyId'). Its interface has no
     reduction axiom, and the fork forbids type-level evaluation of its body.
     Its interface can still carry a Core unfolding for value-level calls.

The importer enforces rule (2) in type context ('stInType' = 'True', entered
by 'trKind', 'trTy', 'tyExpr', 'trCo', and 'trRCo'):

  * With @--dep@, a non-source-table upstream function is a plain 'BVar' row
    (no 'BTransparent', 'BDef', or 'BUpDef' equation), and its interface
    unfolding is stripped. It is opaque in types and cannot reduce.
  * Without @--dep@, 'varRef', 'tyIdRef', and 'inlineExt' refuse to expand
    any interface unfolding of a withheld or uninterpreted identifier (or of
    an identifier whose interface unfolding transitively reaches one) when
    'stInType' is 'True', before consulting value-level caches such as
    'stSharedDefs' and 'stExternalMembers'.
  * 'tyIdRef' also refuses any unbound identifier without a source table in
    'R.TermVarTy', 'R.TermAppTy', and 'R.TermAppCo'.
  * 'sourceFun' never matches a withheld or uninterpreted identifier via its
    name fallback.

Value-level translation runs with 'stInType' = 'False', so standalone checks
and self-host modules can still inline ordinary value-level helpers whose
interface carries @WithheldBodyId@.
-}

{- | Run an action in type context, where withheld interface unfoldings cannot expand.
See Note [Withheld bodies].
-}
inTypeContext :: M a -> M a
inTypeContext (M action) = M $ \st ->
    if stInType st
        then action st
        else case action st{stInType = True} of
            Left err -> Left err
            Right (a, st') -> Right (a, st'{stInType = False})

{- | Whether an identifier is withheld or uninterpreted in Core or in 'ExtEnv'.
See Note [Withheld bodies].
-}
isWithheldOrUninterp :: ExtEnv -> Var -> Bool
isWithheldOrUninterp ext v =
    check v || (isId v && maybe False check (Map.lookup (idName v) (extIds ext)))
  where
    check u = isId u && (isWithheldBodyId u || isJust (uninterpTableId_maybe u))

{- | Whether an external identifier is withheld or uninterpreted, or its
interface unfolding transitively references one. See Note [Withheld bodies].
-}
reachesWithheld :: Id -> M Bool
reachesWithheld v = do
    st <- M (\s -> Right (s, s))
    let ext = stExt st
    if isWithheldOrUninterp ext v
        then pure True
        else case Map.lookup (idName v) (stExtWithheld st) of
            Just b -> pure b
            Nothing ->
                let b = go ext Set.empty [v]
                 in M (\s -> Right (b, s{stExtWithheld = Map.insert (idName v) b (stExtWithheld s)}))
  where
    go _ _ [] = False
    go ext seen (u : us)
        | isWithheldOrUninterp ext u = True
        | idName u `Set.member` seen = go ext seen us
        | otherwise =
            let seen' = Set.insert (idName u) seen
                mRhs =
                    Core.maybeUnfoldingTemplate (realIdUnfolding u)
                        <|> (Map.lookup (idName u) (extIds ext) >>= Core.maybeUnfoldingTemplate . realIdUnfolding)
                nexts = case mRhs of
                    Nothing -> []
                    Just rhs -> [w | nm <- exprAllVarNames rhs, Just w <- [Map.lookup nm (extIds ext)]]
             in go ext seen' (nexts ++ us)

-- | The importer monad: state and failure with a message.
newtype M a = M (St -> Either String (a, St))

instance Functor M where
    fmap f (M m) = M (\s -> fmap (\(a, s') -> (f a, s')) (m s))

instance Applicative M where
    pure a = M (\s -> Right (a, s))
    M mf <*> M ma =
        M
            ( \s -> case mf s of
                Left err -> Left err
                Right (f, s') -> fmap (\(a, s'') -> (f a, s'')) (ma s')
            )

instance Monad M where
    M m >>= k =
        M
            ( \s -> case m s of
                Left err -> Left err
                Right (a, s') -> let M m' = k a in m' s'
            )

failM :: String -> M a
failM err = M (\_ -> Left err)

-- | Run an action; on failure, keep the old state and return the message.
tryM :: M a -> M (Either String a)
tryM (M m) =
    M
        ( \s -> case m s of
            Left err -> Right (Left err, s)
            Right (a, s') -> Right (Right a, s')
        )

pp :: (Outputable a) => a -> String
pp = showSDocUnsafe . ppr

-- | Upper bound of the statically shared unary 'Nat' cache.
natCacheLimit :: Int
natCacheLimit = 2048

-- | Statically shared 'Nat' spine so index lookups reuse existing 'Succ' cells.
natCache :: Array Int Nat
natCache = listArray (0, natCacheLimit) (iterate Succ Zero)

-- | Convert a non-negative host 'Int' to a shared unary 'Nat'.
nat :: Int -> Nat
nat n
    | n <= 0 = Zero
    | n <= natCacheLimit = natCache ! n
    | otherwise = iterate Succ (natCache ! natCacheLimit) !! (n - natCacheLimit)

{- | The binders in scope, most recent first: one de Bruijn namespace, as in
the second kernel. 'BAnon' is a binder that the source cannot mention (a
field of an expanded @DEFAULT@ alternative or the outer tuple of a mutually
recursive group). 'BGroup' is the fixed-point tuple binder of a mutually
recursive group; 'BDefGroup' is a member with a source table projected from
an inlined group fixed point. 'BTransparent' is the equation slot of a
transparent row: it holds the name, the type and the body of the value in the
slot below it, in the scope below that value (Note [Transparent source-table
rows]). The equation slot of a group row has no name (Note [Transparent
groups]).
-}

-- | One leading argument peeled from a shared unfolding for Stage 2c pre-application.
data AppliedArg
    = AppTyArg Kind
    | AppTmArg Ty

data Bnd
    = BVar Var
    | BPrimVar Var
    | BCaseDef Id Core.CoreExpr
    | BPackage Id
    | BUnitJoin Id
    | BRefinement Ty Ty
    | BAnon
    | BDef Id Core.CoreExpr Bool
    | BGroup Int [(Id, Ty)]
    | BDefGroup Id Int [(Id, Ty)] [(Id, Core.CoreExpr)] Int (Maybe Expr)
    | BSharedEq SharedEqRecipe
    | BSharedUnfold Name Ty Expr
    | BSharedApplied Name Int [AppliedArg] Expr
    | BUpDef Id Int Expr
    | BUpSlot ModuleName String Ty
    | BTransparent (Maybe Name) Ty Expr

-- | The de Bruijn index of a binder.
indexOf :: Var -> [Bnd] -> Maybe Int
indexOf v = findIndex is
  where
    is (BVar w) = w == v
    is (BPrimVar w) = w == v
    is (BPackage w) = w == v
    is (BCaseDef w _) = w == v
    is (BUnitJoin w) = w == v
    is (BDef w _ _) = w == v
    is (BUpDef w _ _) = w == v
    is BUpSlot{} = False
    is (BGroup _ members) = any ((== v) . fst) members
    is (BDefGroup w _ _ _ _ _) = w == v
    is (BRefinement _ _) = False
    is BAnon = False
    is BSharedEq{} = False
    is BSharedUnfold{} = False
    is BSharedApplied{} = False
    is BTransparent{} = False

{- | The binder of a variable, the first in scope. See Note [Functions with
source tables].
-}
bndOf :: Var -> [Bnd] -> Maybe (Int, Bnd)
bndOf v env = do
    i <- indexOf v env
    pure (i, env !! i)

{- | Member @j@ of the closed group tuple at de Bruijn index @i@: a single-alt
case returning field @j@.
-}
groupProj :: Int -> [Ty] -> Int -> Expr
groupProj i = projectGroup (EVar (nat i))

-- | Select one field from a recursive group or a table of its methods.
projectGroup :: Expr -> [Ty] -> Int -> Expr
projectGroup table tys j =
    ECase TMultMany table (tys !! j) [go 0 tys]
  where
    n = length tys
    go _ [] = EVar (nat (n - 1 - j))
    go k (t : ts) = ELam ModeP TMultMany (shiftTyN k t) (go (k + 1) ts)

-- | Inline a mutually recursive group and project member @j@.
inlineGroup :: [Bnd] -> Int -> [(Id, Ty)] -> [(Id, Core.CoreExpr)] -> Int -> M Expr
inlineGroup env d members pairs j = do
    let tys = map snd members
        groupTy = TCon (nat d)
        tags = map (const TagTm) tys
    rhss <- mapM (trExpr (BGroup d members : env) . snd) pairs
    let groupE = EFix groupTy (ECon (nat d) 0 [] tags [] [] rhss)
    pure (projectGroup groupE tys j)

{- | A reference to a variable: its de Bruijn index, a projection from a
mutually recursive group, the inlined definition of a function with a
source table, or an imported unfolding from 'ExtEnv'.
-}
varRef :: [Bnd] -> Var -> M Expr
varRef env v = case bndOf v env of
    Just (_, BDef f rhs isRec) -> inlineDef env f rhs isRec
    Just (_, BUpDef _ dBase body) -> pure (shiftEN (length env - dBase) body)
    Just (_, BDefGroup _ d members pairs j cached) -> case cached of
        Just table -> pure (projectGroup table (map snd members) j)
        Nothing -> inlineGroup env d members pairs j
    Just (i, BGroup _ members) -> case elemIndex v (map fst members) of
        Just j -> bridgeEnvVar env i v (groupProj i (map (shiftTyN (i + 1) . snd) members) j)
        Nothing -> failM ("importer bug: missing member in group binder: " ++ pp v)
    Just (_, BUnitJoin _) -> failM "unsaturated unboxed-unit join"
    Just (i, BPrimVar _) -> pure (EApp (EVar (nat i)) (EMatch Matchable))
    Just (i, BVar w) -> bridgeEnvVar env i w (EVar (nat i))
    Just (i, BCaseDef w _) -> bridgeEnvVar env i w (EVar (nat i))
    Just (i, _) -> pure (EVar (nat i))
    Nothing
        | not (isId v) -> failM ("free type variable in a term: " ++ pp v)
        | otherwise -> do
            st0 <- M (\s -> Right (s, s))
            when (stInType st0 && isWithheldOrUninterp (stExt st0) v) $
                failM ("withheld or uninterpreted function in a type: " ++ pp v)
            case bndOf v (stTopEnv st0) of
                Just (_, BUpDef _ _ body) ->
                    if isJust (I.elaborateE Zero Zero body)
                        then pure body
                        else failM ("open pinned upstream definition in a declaration: " ++ pp v)
                _ -> case Map.lookup (idName v) (stLocalDefs st0) of
                    Just (f, rhs, isRec) -> do
                        when
                            (stInType st0 && isJust (sourceTableId_maybe f) && not (idName f `Set.member` stPinnedDefs st0))
                            (failM ("unpinned local source-table function not in scope in a type: " ++ pp f))
                        when (length (stSeen st0) >= 8) $ failM ("local unfolding depth limit exceeded: " ++ pp v)
                        inlineDef env f rhs isRec
                    Nothing -> inlineExt env v

{- | Resolve a term identifier in type position ('R.TermVarTy', 'R.TermAppTy',
'R.TermAppCo'). In-scope variables resolve through 'varRef' (where a
non-source-table @--dep@ or local binding is an opaque 'BVar'). An unbound
identifier must have a source table and must not be withheld or uninterpreted.
See Note [Withheld bodies].
-}
tyIdRef :: [Bnd] -> Id -> M Expr
tyIdRef env v = case bndOf v env of
    Just _ -> varRef env v
    Nothing -> do
        ext <- M (\s -> Right (stExt s, s))
        when (isWithheldOrUninterp ext v) $
            failM ("withheld or uninterpreted function in a type: " ++ pp v)
        unless (isJust (sourceTableId_maybe v)) $
            failM ("function without a source table in a type: " ++ pp v)
        varRef env v

-- | The definition of a function with a source table, in the scope of its use.
inlineDef :: [Bnd] -> Id -> Core.CoreExpr -> Bool -> M Expr
inlineDef env f rhs isRec = do
    cached <- M (\s -> Right (Map.lookup (idName f) (stSharedDefs s), s))
    case cached of
        Just sd -> instantiateShared env sd
        Nothing ->
            withSeen (idName f) $
                if isRec
                    then do
                        a <- trTy env (idType f)
                        EFix a <$> trBinderRhs (BVar f : env) f rhs
                    else trBinderRhs env f rhs

-- | Find the de Bruijn index of an in-scope value binder ('BVar' or 'BGroup') for a recursive 'SharedDef'.
sharedVarIndex :: SharedDef -> [Bnd] -> Maybe Int
sharedVarIndex sd env = case sdKind sd of
    SKGroupTuple sg -> findIndex (\case BGroup d' _ -> d' == sgDecl sg; _ -> False) env
    _ -> case bndOf (sdId sd) env of
        Just (i, BVar _) -> Just i
        _ -> Nothing

-- | Instantiate a non-recursive 'SharedDef' at in-scope recursive variables, or return 'sdClosed'.
instantiateShared :: [Bnd] -> SharedDef -> M Expr
instantiateShared env sd = case sdKind sd of
    SKNonRec openBody -> do
        st <- M (\s -> Right (s, s))
        let resolve k = case lookupSharedCanon st k of
                Just dep -> case sharedVarIndex dep env of
                    Just i -> Just (sdTy dep, EVar (nat i))
                    Nothing -> Just (sdTy dep, sdClosed dep)
                Nothing -> Nothing
        case mapM resolve (sdDeps sd) of
            Just depPairs -> pure (wrapAppLams depPairs openBody)
            Nothing -> pure (sdClosed sd)
    _ -> pure (sdClosed sd)

-- | Expand 'SharedDef' keys through non-recursive definitions to their canonical recursive keys.
expandRecKeys :: Map.Map Name SharedDef -> [Name] -> [Name]
expandRecKeys defs = nub . concatMap go
  where
    go k = case Map.lookup k defs of
        Just sd -> case sdKind sd of
            SKNonRec _ -> concatMap go (sdDeps sd)
            _ -> [canonSharedKey sd]
        Nothing -> []

-- | Expand 'SharedDef' keys through non-recursive definitions to individual recursive member keys.
expandMemberKeys :: Map.Map Name SharedDef -> Map.Map Name SharedDef -> [Name] -> [Name]
expandMemberKeys defs groups = nub . concatMap go
  where
    go k = case Map.lookup k defs of
        Just sd -> case sdKind sd of
            SKNonRec _ -> concatMap goCanon (sdDeps sd)
            SKGroupTuple sg -> map idName (sgIds sg)
            _ -> [sdKey sd]
        Nothing -> goCanon k
    goCanon k = case Map.lookup k groups of
        Just sd | SKGroupTuple sg <- sdKind sd -> map idName (sgIds sg)
        _ -> case Map.lookup k defs of
            Just sd -> case sdKind sd of
                SKNonRec _ -> concatMap goCanon (sdDeps sd)
                SKGroupTuple sg -> map idName (sgIds sg)
                _ -> [sdKey sd]
            Nothing -> []

-- | Shift an expression by @k@ binders at index zero in one traversal.
shiftEN :: Int -> Expr -> Expr
shiftEN k e
    | k <= 0 = e
    | otherwise = shiftByE k 0 e

-- | Build non-dependent constructor field slots, shifting each field past earlier field binders.
mkFieldSlots :: [Ty] -> [Slot]
mkFieldSlots = zipWith (\i t -> SField TMultMany (shiftTyN i t)) [0 ..]

-- | Shift a type by @k@ binders at index zero in one traversal.
shiftTyN :: Int -> Ty -> Ty
shiftTyN k t
    | k <= 0 = t
    | otherwise = shiftByTy k 0 t

-- | Shift a nominal coercion by @k@ binders at index zero in one traversal.
shiftCoN :: Int -> Co -> Co
shiftCoN k c
    | k <= 0 = c
    | otherwise = shiftByCo k 0 c

-- | Shift a de Bruijn index by @k@ at cutoff @c@, sharing the resulting 'Nat' spine.
shiftVarBy :: Int -> Int -> Nat -> Nat
shiftVarBy k c x =
    let xi = natToInt x
     in if xi < c then nat xi else nat (xi + k)

-- | Shift a kind by @k@ binders at cutoff @c@.
shiftByKind :: Int -> Int -> Kind -> Kind
shiftByKind _ _ KType = KType
shiftByKind _ _ (KUnboxed rep) = KUnboxed rep
shiftByKind k c (KTy a) = KTy (shiftByTy k c a)
shiftByKind k c (KFun m k1 k2) = KFun (shiftByTy k c m) (shiftByKind k c k1) (shiftByKind k (c + 1) k2)
shiftByKind k c (KCoFun t1 t2 k2) = KCoFun (shiftByTy k c t1) (shiftByTy k c t2) (shiftByKind k (c + 1) k2)

-- | Shift a type by @k@ binders at cutoff @c@.
shiftByTy :: Int -> Int -> Ty -> Ty
shiftByTy _ _ TMatchability = TMatchability
shiftByTy _ _ TMultiplicity = TMultiplicity
shiftByTy _ _ TMultOne = TMultOne
shiftByTy _ _ TMultMany = TMultMany
shiftByTy k c (TMultMul p q) = TMultMul (shiftByTy k c p) (shiftByTy k c q)
shiftByTy _ _ TSize = TSize
shiftByTy _ _ TExtSize = TExtSize
shiftByTy _ _ TSize0 = TSize0
shiftByTy k c (TSizeUp i) = TSizeUp (shiftByTy k c i)
shiftByTy k c (TSizeMax i j) = TSizeMax (shiftByTy k c i) (shiftByTy k c j)
shiftByTy k c (TSizeFin i) = TSizeFin (shiftByTy k c i)
shiftByTy _ _ TSizeInfty = TSizeInfty
shiftByTy k c (TSizeLt s i j) = TSizeLt s (shiftByTy k c i) (shiftByTy k c j)
shiftByTy k c (TSizeLe s i j) = TSizeLe s (shiftByTy k c i) (shiftByTy k c j)
shiftByTy k c (TSizeSub a b) = TSizeSub (shiftByTy k c a) (shiftByTy k c b)
shiftByTy k c (TDelayed s i fn) = TDelayed s (shiftByTy k c i) (shiftByTy k c fn)
shiftByTy k c (TSizeArr p b) = TSizeArr (shiftByTy k c p) (shiftByTy k c b)
shiftByTy k c (TVar x) = TVar (shiftVarBy k c x)
shiftByTy k c (TArr tm mf mp a b) = TArr tm (shiftByTy k c mf) (shiftByTy k c mp) (shiftByTy k c a) (shiftByTy k c b)
shiftByTy k c (TAll tm mf ka b) = TAll tm (shiftByTy k c mf) (shiftByKind k c ka) (shiftByTy k (c + 1) b)
shiftByTy k c (TExists flag ka b) = TExists flag (shiftByKind k c ka) (shiftByTy k (c + 1) b)
shiftByTy k c (TPi tm vis mp a b) = TPi tm vis (shiftByTy k c mp) (shiftByTy k c a) (shiftByTy k (c + 1) b)
shiftByTy k c (TCoArr t1 t2 b) = TCoArr (shiftByTy k c t1) (shiftByTy k c t2) (shiftByTy k (c + 1) b)
shiftByTy k c (TCoArrR t1 t2 b) = TCoArrR (shiftByTy k c t1) (shiftByTy k c t2) (shiftByTy k (c + 1) b)
shiftByTy k c (THidden p) = THidden (shiftByE k c p)
shiftByTy k c (TFam f args) = TFam f (map (shiftByTy k c) args)
shiftByTy _ _ (TCon d) = TCon d
shiftByTy _ _ (TPrim p) = TPrim p
shiftByTy k c (TSolo a) = TSolo (shiftByTy k c a)
shiftByTy k c (TApp f a) = TApp (shiftByTy k c f) (shiftByTy k c a)
shiftByTy k c (TCast t kco) = TCast (shiftByTy k c t) (shiftByKCo k c kco)
shiftByTy k c (TCApp f co) = TCApp (shiftByTy k c f) (shiftByCo k c co)
shiftByTy k c (TPro d i ts fs) = TPro d i (map (shiftByTy k c) ts) (map (shiftByTy k c) fs)
shiftByTy k c (TTm e) = TTm (shiftByE k c e)

-- | Shift a kind coercion by @k@ binders at cutoff @c@.
shiftByKCo :: Int -> Int -> KCo -> KCo
shiftByKCo k c (KCoRefl kind) = KCoRefl (shiftByKind k c kind)
shiftByKCo k c (KCoSym kco) = KCoSym (shiftByKCo k c kco)
shiftByKCo k c (KCoTrans k1 k2) = KCoTrans (shiftByKCo k c k1) (shiftByKCo k c k2)
shiftByKCo k c (KCoTy co) = KCoTy (shiftByCo k c co)
shiftByKCo k c (KCoFunK cm k1 k2) = KCoFunK (shiftByCo k c cm) (shiftByKCo k c k1) (shiftByKCo k (c + 1) k2)
shiftByKCo k c (KCoCoFun e1 e2 kb) = KCoCoFun (shiftByCo k c e1) (shiftByCo k c e2) (shiftByKCo k (c + 1) kb)
shiftByKCo k c (KCoAllDom rco) = KCoAllDom (shiftByRCo k c rco)

-- | Shift a nominal coercion by @k@ binders at cutoff @c@.
shiftByCo :: Int -> Int -> Co -> Co
shiftByCo k c (CoVar x) = CoVar (shiftVarBy k c x)
shiftByCo k c (CoRefl t) = CoRefl (shiftByTy k c t)
shiftByCo k c (CoSym co) = CoSym (shiftByCo k c co)
shiftByCo k c (CoTrans c1 c2) = CoTrans (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoFamily f i ts as) = CoFamily f i (map (shiftByTy k c) ts) (map (shiftByTy k c) as)
shiftByCo k c (CoFamilyCong f cs) = CoFamilyCong f (map (shiftByCo k c) cs)
shiftByCo k c (CoCon d ks) = CoCon d (map (shiftByCo k c) ks)
shiftByCo k c (CoApp c1 c2) = CoApp (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoCApp c0 c1 c2) = CoCApp (shiftByCo k c c0) (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoAppL co) = CoAppL (shiftByCo k c co)
shiftByCo k c (CoAppR co) = CoAppR (shiftByCo k c co)
shiftByCo k c (CoPro d i ts ks) = CoPro d i (map (shiftByTy k c) ts) (map (shiftByCo k c) ks)
shiftByCo k c (CoStep e e') = CoStep (shiftByE k c e) (shiftByE k c e')
shiftByCo k c (CoNth n co) = CoNth n (shiftByCo k c co)
shiftByCo k c (CoCaseR q i k1 k2 r s0 ks) = CoCaseR (shiftByTy k c q) (shiftByCo k c i) (shiftByCo k c k1) (shiftByCo k c k2) (shiftByCo k c r) (shiftByCo k c s0) (map (shiftByCo k c) ks)
shiftByCo k c (CoCase q r s0 ks) = CoCase (shiftByTy k c q) (shiftByCo k c r) (shiftByCo k c s0) (map (shiftByCo k c) ks)
shiftByCo k c (CoCall f ks) = CoCall (shiftByE k c f) (map (shiftByCo k c) ks)
shiftByCo k c (CoFunExt d f g p) = CoFunExt d (shiftByTy k c f) (shiftByTy k c g) (shiftByE k c p)
shiftByCo k c (CoFieldR j n xs kos es rco) = CoFieldR j n (map (shiftByTy k c) xs) (map (shiftByRArg k c) kos) (map (shiftByE k c) es) (shiftByRCo k c rco)
shiftByCo k c (CoCoArrL rco) = CoCoArrL (shiftByRCo k c rco)
shiftByCo k c (CoCoArrR rco) = CoCoArrR (shiftByRCo k c rco)
shiftByCo k c (CoKindDom kco) = CoKindDom (shiftByKCo k c kco)
shiftByCo k c (CoMultMul c1 c2) = CoMultMul (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSelMult co) = CoSelMult (shiftByCo k c co)
shiftByCo k c (CoSelMultR rco) = CoSelMultR (shiftByRCo k c rco)
shiftByCo k c (CoSizeUp co) = CoSizeUp (shiftByCo k c co)
shiftByCo k c (CoSizeUpDom co) = CoSizeUpDom (shiftByCo k c co)
shiftByCo k c (CoSizeMax c1 c2) = CoSizeMax (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeFin co) = CoSizeFin (shiftByCo k c co)
shiftByCo k c (CoSizeFinDom co) = CoSizeFinDom (shiftByCo k c co)
shiftByCo k c (CoSizeLt s c1 c2) = CoSizeLt s (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeLe s c1 c2) = CoSizeLe s (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeOrdL co) = CoSizeOrdL (shiftByCo k c co)
shiftByCo k c (CoSizeOrdR co) = CoSizeOrdR (shiftByCo k c co)
shiftByCo k c (CoSizeSub c1 c2) = CoSizeSub (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeSubL co) = CoSizeSubL (shiftByCo k c co)
shiftByCo k c (CoSizeSubR co) = CoSizeSubR (shiftByCo k c co)
shiftByCo k c (CoDelayed s c1 c2) = CoDelayed s (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoDelayedSize r) = CoDelayedSize (shiftByRCo k c r)
shiftByCo k c (CoDelayedFn r) = CoDelayedFn (shiftByRCo k c r)
shiftByCo k c (CoSizeArr c1 c2) = CoSizeArr (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeArrDom r) = CoSizeArrDom (shiftByRCo k c r)
shiftByCo k c (CoSizeArrCod co) = CoSizeArrCod (shiftByCo k c co)
shiftByCo k c (CoArr tm mf cpi c1 c2) = CoArr tm (shiftByTy k c mf) (shiftByCo k c cpi) (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoAll tm mf ka co) = CoAll tm (shiftByTy k c mf) (shiftByKind k c ka) (shiftByCo k (c + 1) co)
shiftByCo k c (CoAllD tm cm kco co) = CoAllD tm (shiftByCo k c cm) (shiftByKCo k c kco) (shiftByCo k (c + 1) co)
shiftByCo k c (CoExists flag co) = CoExists flag (shiftByCo k c co)
shiftByCo k c (CoPi tm vl vr mp a co) = CoPi tm vl vr (shiftByTy k c mp) (shiftByTy k c a) (shiftByCo k (c + 1) co)
shiftByCo k c (CoPiD tm vl vr cpi c1 c2) = CoPiD tm vl vr (shiftByCo k c cpi) (shiftByCo k c c1) (shiftByCo k (c + 1) c2)
shiftByCo k c (CoCoArr e1 e2 b) = CoCoArr (shiftByCo k c e1) (shiftByCo k c e2) (shiftByCo k (c + 1) b)
shiftByCo k c (CoPiDom co) = CoPiDom (shiftByCo k c co)
shiftByCo k c (CoDom co) = CoDom (shiftByCo k c co)
shiftByCo k c (CoCod co) = CoCod (shiftByCo k c co)
shiftByCo k c (CoInst co arg) = CoInst (shiftByCo k c co) (shiftByCo k c arg)
shiftByCo k c (CoInstR co arg) = CoInstR (shiftByCo k c co) (shiftByCo k c arg)
shiftByCo k c (CoCoInst co c1 c2) = CoCoInst (shiftByCo k c co) (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoGReflFun t kco) = CoGReflFun (shiftByTy k c t) (shiftByKCo k c kco)
shiftByCo k c (CoGRefl t co) = CoGRefl (shiftByTy k c t) (shiftByCo k c co)
shiftByCo k c (CoLam tm mp ca cb) = CoLam tm (shiftByTy k c mp) (shiftByCo k c ca) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoLamR tm vl vr mp ca cb) = CoLamR tm vl vr (shiftByTy k c mp) (shiftByCo k c ca) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoTLam tm kco cb) = CoTLam tm (shiftByKCo k c kco) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoCoLam e1 e2 cb) = CoCoLam (shiftByCo k c e1) (shiftByCo k c e2) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoFix ca cb) = CoFix (shiftByCo k c ca) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoLet mp ca ce cb) = CoLet (shiftByTy k c mp) (shiftByCo k c ca) (shiftByCo k c ce) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoAbsurd dr c1 c2) = CoAbsurd (shiftByCo k c dr) (shiftByCo k c c1) (shiftByCo k c c2)

-- | Shift a representational coercion by @k@ binders at cutoff @c@.
shiftByRCo :: Int -> Int -> RCo -> RCo
shiftByRCo k c (RCoVar x) = RCoVar (shiftVarBy k c x)
shiftByRCo k c (RCoRefl t) = RCoRefl (shiftByTy k c t)
shiftByRCo k c (RCoSym r) = RCoSym (shiftByRCo k c r)
shiftByRCo k c (RCoTrans r1 r2) = RCoTrans (shiftByRCo k c r1) (shiftByRCo k c r2)
shiftByRCo k c (RCoSub co) = RCoSub (shiftByCo k c co)
shiftByRCo k c (RCoNew d ts) = RCoNew d (map (shiftByTy k c) ts)
shiftByRCo k c (RCoArr tm mf cpi r1 r2) = RCoArr tm (shiftByTy k c mf) (shiftByCo k c cpi) (shiftByRCo k c r1) (shiftByRCo k c r2)
shiftByRCo k c (RCoAll tm mf ka r) = RCoAll tm (shiftByTy k c mf) (shiftByKind k c ka) (shiftByRCo k (c + 1) r)
shiftByRCo k c (RCoAllD tm cm kco r) = RCoAllD tm (shiftByCo k c cm) (shiftByKCo k c kco) (shiftByRCo k (c + 1) r)
shiftByRCo k c (RCoReplay a b orig cur) = RCoReplay (shiftByTy k c a) (shiftByTy k c b) (shiftByE k c orig) (shiftByE k c cur)
shiftByRCo k c (RCoPackPush l r p co) = RCoPackPush (shiftByTy k c l) (shiftByTy k c r) (shiftByE k c p) (shiftByRCo k c co)
shiftByRCo k c (RCoExists flag r) = RCoExists flag (shiftByRCo k c r)
shiftByRCo k c (RCoPi tm vl vr mp a r) = RCoPi tm vl vr (shiftByTy k c mp) (shiftByTy k c a) (shiftByRCo k (c + 1) r)
shiftByRCo k c (RCoPiD tm vl vr cpi c1 r2) = RCoPiD tm vl vr (shiftByCo k c cpi) (shiftByCo k c c1) (shiftByRCo k (c + 1) r2)
shiftByRCo k c (RCoCon d rargs) = RCoCon d (map (shiftByRArg k c) rargs)
shiftByRCo k c (RCoApp r co) = RCoApp (shiftByRCo k c r) (shiftByCo k c co)
shiftByRCo k c (RCoDom r) = RCoDom (shiftByRCo k c r)
shiftByRCo k c (RCoCod r) = RCoCod (shiftByRCo k c r)
shiftByRCo k c (RCoInst r t) = RCoInst (shiftByRCo k c r) (shiftByTy k c t)
shiftByRCo k c (RCoInstK r t) = RCoInstK (shiftByRCo k c r) (shiftByTy k c t)
shiftByRCo k c (RCoInstArr r t) = RCoInstArr (shiftByRCo k c r) (shiftByTy k c t)
shiftByRCo k c (RCoPiDom r) = RCoPiDom (shiftByRCo k c r)
shiftByRCo k c (RCoFunDom r) = RCoFunDom (shiftByRCo k c r)
shiftByRCo k c (RCoRCoArrL r) = RCoRCoArrL (shiftByRCo k c r)
shiftByRCo k c (RCoRCoArrR r) = RCoRCoArrR (shiftByRCo k c r)
shiftByRCo k c (RCoInstR r e) = RCoInstR (shiftByRCo k c r) (shiftByE k c e)
shiftByRCo k c (RCoFunInst r e) = RCoFunInst (shiftByRCo k c r) (shiftByE k c e)
shiftByRCo k c (RCoCoInst r co) = RCoCoInst (shiftByRCo k c r) (shiftByCo k c co)
shiftByRCo k c (RCoRCoInst r co) = RCoRCoInst (shiftByRCo k c r) (shiftByRCo k c co)
shiftByRCo k c (RCoField j n xs kos es r) = RCoField j n (map (shiftByTy k c) xs) (map (shiftByRArg k c) kos) (map (shiftByE k c) es) (shiftByRCo k c r)
shiftByRCo k c (RCoSizeArr co r) = RCoSizeArr (shiftByCo k c co) (shiftByRCo k c r)
shiftByRCo k c (RCoSizeArrCod r) = RCoSizeArrCod (shiftByRCo k c r)
shiftByRCo k c (RCoSoloField r) = RCoSoloField (shiftByRCo k c r)

-- | Shift a representational argument by @k@ binders at cutoff @c@.
shiftByRArg :: Int -> Int -> RArg -> RArg
shiftByRArg k c (RANom co) = RANom (shiftByCo k c co)
shiftByRArg k c (RARep r) = RARep (shiftByRCo k c r)
shiftByRArg k c (RAPhant t1 t2) = RAPhant (shiftByTy k c t1) (shiftByTy k c t2)
shiftByRArg k c (RASizeOrd ev) = RASizeOrd (shiftBySizeOrdEv k c ev)
shiftByRArg k c (RASizeSub ev) = RASizeSub (shiftBySizeSubEv k c ev)

-- | Shift zero-bit size ordering evidence by @k@ binders at cutoff @c@.
shiftBySizeOrdEv :: Int -> Int -> SizeOrdEv -> SizeOrdEv
shiftBySizeOrdEv k c (SOrdVar x) = SOrdVar (shiftVarBy k c x)
shiftBySizeOrdEv k c (SOrdCast ev c1 c2) = SOrdCast (shiftBySizeOrdEv k c ev) (shiftByCo k c c1) (shiftByCo k c c2)
shiftBySizeOrdEv k c (SOrdReflLe s t) = SOrdReflLe s (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdZeroLe t) = SOrdZeroLe (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdUpLt t) = SOrdUpLt (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdTransLe s e1 e2) = SOrdTransLe s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdTransLt s e1 e2) = SOrdTransLt s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdTransLtLe s e1 e2) = SOrdTransLtLe s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdTransLeLt s e1 e2) = SOrdTransLeLt s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdLtToLe e1) = SOrdLtToLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdUpMonoLe e1) = SOrdUpMonoLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdUpMonoLt e1) = SOrdUpMonoLt (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdLtUp e1) = SOrdLtUp (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdUpLe e1) = SOrdUpLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdMaxL t1 t2) = SOrdMaxL (shiftByTy k c t1) (shiftByTy k c t2)
shiftBySizeOrdEv k c (SOrdMaxR t1 t2) = SOrdMaxR (shiftByTy k c t1) (shiftByTy k c t2)
shiftBySizeOrdEv k c (SOrdMaxLubLe e1 e2) = SOrdMaxLubLe (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdMaxLubLt s e1 e2) = SOrdMaxLubLt s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdFinInf t) = SOrdFinInf (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdLeInf t) = SOrdLeInf (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdExtZeroLe t) = SOrdExtZeroLe (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdFinMonoLe e1) = SOrdFinMonoLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdFinUnpackLe e1) = SOrdFinUnpackLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdFinLt e1) = SOrdFinLt (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdFinUnpackLt e1) = SOrdFinUnpackLt (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdExtLtToLe e1) = SOrdExtLtToLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdExtUpLe e1) = SOrdExtUpLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdExtLtToUpLe e1) = SOrdExtLtToUpLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdExtMaxLubLe e1 e2) = SOrdExtMaxLubLe (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)

-- | Shift zero-bit size subtyping evidence by @k@ binders at cutoff @c@.
shiftBySizeSubEv :: Int -> Int -> SizeSubEv -> SizeSubEv
shiftBySizeSubEv k c (SSubVar x) = SSubVar (shiftVarBy k c x)
shiftBySizeSubEv k c (SubCast ev co) = SubCast (shiftBySizeSubEv k c ev) (shiftByCo k c co)
shiftBySizeSubEv k c (SubRefl t) = SubRefl (shiftByTy k c t)
shiftBySizeSubEv k c (SubTrans e1 e2) = SubTrans (shiftBySizeSubEv k c e1) (shiftBySizeSubEv k c e2)
shiftBySizeSubEv k c (SubFun tm mf mp e1 e2) = SubFun tm (shiftByTy k c mf) (shiftByTy k c mp) (shiftBySizeSubEv k c e1) (shiftBySizeSubEv k c e2)
shiftBySizeSubEv k c (SubDelay s i j fn1 fn2 ordEv subEv) =
    SubDelay s (shiftByTy k c i) (shiftByTy k c j) (shiftByTy k c fn1) (shiftByTy k c fn2) (shiftBySizeOrdEv k c ordEv) (shiftBySizeSubEv k (c + 2) subEv)

-- | Shift a directed sub-multiplicity witness by @k@ binders at cutoff @c@.
shiftBySubMultCo :: Int -> Int -> SubMultCo -> SubMultCo
shiftBySubMultCo k c (SMCoRefl t) = SMCoRefl (shiftByTy k c t)
shiftBySubMultCo k c (SMCoOne tm mf w a b) = SMCoOne tm (shiftByTy k c mf) (shiftByTy k c w) (shiftByTy k c a) (shiftByTy k c b)
shiftBySubMultCo k c (SMCoArr tm mf mp sc1 sc2) = SMCoArr tm (shiftByTy k c mf) (shiftByTy k c mp) (shiftBySubMultCo k c sc1) (shiftBySubMultCo k c sc2)
shiftBySubMultCo k c (SMCoAll tm mf ka sc) = SMCoAll tm (shiftByTy k c mf) (shiftByKind k c ka) (shiftBySubMultCo k (c + 1) sc)
shiftBySubMultCo k c (SMCoPi tm vis mp a sc) = SMCoPi tm vis (shiftByTy k c mp) (shiftByTy k c a) (shiftBySubMultCo k (c + 1) sc)
shiftBySubMultCo k c (SMCoTrans sc1 sc2) = SMCoTrans (shiftBySubMultCo k c sc1) (shiftBySubMultCo k c sc2)

-- | Shift an expression by @k@ binders at cutoff @c@.
shiftByE :: Int -> Int -> Expr -> Expr
shiftByE _ _ (EMatch m) = EMatch m
shiftByE _ _ EMultOne = EMultOne
shiftByE _ _ EMultMany = EMultMany
shiftByE k c (EMultMul e1 e2) = EMultMul (shiftByE k c e1) (shiftByE k c e2)
shiftByE _ _ ESize0 = ESize0
shiftByE k c (ESizeUp e) = ESizeUp (shiftByE k c e)
shiftByE k c (ESizeMax e1 e2) = ESizeMax (shiftByE k c e1) (shiftByE k c e2)
shiftByE k c (ESizeFin e) = ESizeFin (shiftByE k c e)
shiftByE _ _ ESizeInfty = ESizeInfty
shiftByE k c (EVar x) = EVar (shiftVarBy k c x)
shiftByE k c (ELam tm mp a b) = ELam tm (shiftByTy k c mp) (shiftByTy k c a) (shiftByE k (c + 1) b)
shiftByE k c (ELamR tm vis mp a b) = ELamR tm vis (shiftByTy k c mp) (shiftByTy k c a) (shiftByE k (c + 1) b)
shiftByE k c (EApp f e) = EApp (shiftByE k c f) (shiftByE k c e)
shiftByE k c (ETLam tm ka b) = ETLam tm (shiftByKind k c ka) (shiftByE k (c + 1) b)
shiftByE k c (ETApp e t) = ETApp (shiftByE k c e) (shiftByTy k c t)
shiftByE k c (ECoLam t1 t2 b) = ECoLam (shiftByTy k c t1) (shiftByTy k c t2) (shiftByE k (c + 1) b)
shiftByE k c (ECoLamR t1 t2 b) = ECoLamR (shiftByTy k c t1) (shiftByTy k c t2) (shiftByE k (c + 1) b)
shiftByE k c (EPack ty w e) = EPack (shiftByTy k c ty) (shiftByTy k c w) (shiftByE k c e)
shiftByE k c (EUnpack q t p r body) = EUnpack (shiftByTy k c q) (shiftByTy k c t) (shiftByE k c p) (shiftByTy k c r) (shiftByE k (c + 2) body)
shiftByE k c (EObservedField t p q) = EObservedField (shiftByTy k c t) (shiftByE k c p) (shiftByE k c q)
shiftByE k c (EPrivateField t p q) = EPrivateField (shiftByTy k c t) (shiftByE k c p) (shiftByE k c q)
shiftByE k c (EObservedCase t p e r arms) = EObservedCase (shiftByTy k c t) (shiftByE k c p) (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k (c + 2)) arms)
shiftByE k c (EUnpackNested t e r arms) = EUnpackNested (shiftByTy k c t) (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k (c + 2)) arms)
shiftByE k c (EUnpackCase t e r arms) = EUnpackCase (shiftByTy k c t) (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k (c + 1)) arms)
shiftByE k c (EUnpackPack q ty w e body) = EUnpackPack (shiftByTy k c q) (shiftByTy k c ty) (shiftByTy k c w) (shiftByE k c e) (shiftByE k (c + 2) body)
shiftByE k c (ECoApp e co) = ECoApp (shiftByE k c e) (shiftByCo k c co)
shiftByE k c (ECoAppR e co) = ECoAppR (shiftByE k c e) (shiftByRCo k c co)
shiftByE k c (ECast e co) = ECast (shiftByE k c e) (shiftByCo k c co)
shiftByE k c (ECastR e r) = ECastR (shiftByE k c e) (shiftByRCo k c r)
shiftByE k c (ESubMult e sc) = ESubMult (shiftByE k c e) (shiftBySubMultCo k c sc)
shiftByE k c (ESizeOrdLam p b) = ESizeOrdLam (shiftByTy k c p) (shiftByE k (c + 1) b)
shiftByE k c (ESizeSubLam a b body) = ESizeSubLam (shiftByTy k c a) (shiftByTy k c b) (shiftByE k (c + 1) body)
shiftByE k c (ESizeOrdApp f ev) = ESizeOrdApp (shiftByE k c f) (shiftBySizeOrdEv k c ev)
shiftByE k c (ESizeSubApp f ev) = ESizeSubApp (shiftByE k c f) (shiftBySizeSubEv k c ev)
shiftByE k c (EDelay s i fn e) = EDelay s (shiftByTy k c i) (shiftByTy k c fn) (shiftByE k c e)
shiftByE k c (EForce j ev e) = EForce (shiftByTy k c j) (shiftBySizeOrdEv k c ev) (shiftByE k c e)
shiftByE k c (ECoerceSize e ev) = ECoerceSize (shiftByE k c e) (shiftBySizeSubEv k c ev)
shiftByE k c (ECon d i ts ord xs kos es) = ECon d i (map (shiftByTy k c) ts) ord (map (shiftByTy k c) xs) (map (shiftByRArg k c) kos) (map (shiftByE k c) es)
shiftByE k c (ECaseMatch e r m u) = ECaseMatch (shiftByE k c e) (shiftByTy k c r) (shiftByE k c m) (shiftByE k c u)
shiftByE k c (EIntAdd w a b) = EIntAdd w (shiftByE k c a) (shiftByE k c b)
shiftByE k c (ESolo e) = ESolo (shiftByE k c e)
shiftByE k c (ECaseSolo p arm) = ECaseSolo (shiftByE k c p) (shiftByE k c arm)
shiftByE k c (ECaseLit e r keys alts def) = ECaseLit (shiftByE k c e) (shiftByTy k c r) keys (map (shiftByE k (c + 1)) alts) (shiftByE k (c + 1) def)
shiftByE k c (ECase q e r alts) = ECase (shiftByTy k c q) (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k c) alts)
shiftByE k c (ECaseR q i e co r alts) = ECaseR (shiftByTy k c q) (shiftByTy k c i) (shiftByE k c e) (shiftByCo k c co) (shiftByTy k c r) (map (shiftByE k c) alts)
shiftByE k c (ELet mp a e b) = ELet (shiftByTy k c mp) (shiftByTy k c a) (shiftByE k c e) (shiftByE k (c + 1) b)
shiftByE _ _ (ELit l) = ELit l
shiftByE k c (EFix a e) = EFix (shiftByTy k c a) (shiftByE k (c + 1) e)
shiftByE k c (ETy t) = ETy (shiftByTy k c t)
shiftByE k c (EAbsurd r co) = EAbsurd (shiftByTy k c r) (shiftByCo k c co)

-- | Chain a non-empty list of nominal coercions with 'CoTrans'.
chainTrans :: [Co] -> Co
chainTrans = foldr1 CoTrans

-- | Apply curried 'ELamR Specified' abstractions to arguments in outer scope.
wrapAppLams :: [(Ty, Expr)] -> Expr -> Expr
wrapAppLams [] body = body
wrapAppLams deps body =
    let lam = foldr (\(t, _) acc -> ELamR ModeP Specified TMultMany t acc) body deps
     in foldl EApp lam (map snd deps)

-- | Take @n@ deterministic kernel steps from an expression and return their chain coercion.
betaChain :: Sig -> Expr -> Int -> Maybe (Co, Expr)
betaChain _ e 0 = Just (CoRefl (reflect e), e)
betaChain sig e n = do
    e1 <- stepExpr sig e
    let c1 = CoStep e e1
    if n == 1
        then Just (c1, e1)
        else do
            (c2, e2) <- betaChain sig e1 (n - 1)
            Just (CoTrans c1 c2, e2)

-- | Collect type constructors inside a coercion. When @includeApp@ is 'True', include 'R.TyConAppCo' heads.
coTyCons :: Bool -> R.Coercion -> [TyCon]
coTyCons includeApp = go
  where
    go co = case co of
        R.Refl _ -> []
        R.GRefl _ _ mco -> mcoTyCons mco
        R.TyConAppCo _ tc cos -> (if includeApp then (tc :) else id) (concatMap go cos)
        R.AppCo c1 c2 -> go c1 ++ go c2
        R.ForAllCo _ _ _ mco kco bco -> go mco ++ mcoTyCons kco ++ go bco
        R.FunCo _ _ _ ma mult c1 c2 -> go ma ++ go mult ++ go c1 ++ go c2
        R.DepFunCo _ _ _ dco bco -> mcoTyCons dco ++ go bco
        R.CoVarCo _ -> []
        R.AxiomCo rule cos -> maybe [] (: []) (Fam.ordinaryRuleTyCon rule) ++ concatMap go cos
        R.UnivCo _ _ _ _ _ -> []
        R.SymCo c -> go c
        R.TransCo c1 c2 -> go c1 ++ go c2
        R.SelCo _ c -> go c
        R.LRCo _ c -> go c
        R.InstCo c1 c2 -> go c1 ++ go c2
        R.KindCo c -> go c
        R.SubCo c -> go c
        R.TermAppCo _ c -> go c
        R.HoleCo _ -> []
    mcoTyCons R.MRefl = []
    mcoTyCons (R.MCo c) = go c

-- | Collect type constructors appearing inside coercions of a Core expression.
exprCoTyCons :: Bool -> Core.CoreExpr -> [TyCon]
exprCoTyCons includeApp = go
  where
    go (Core.App f a) = go f ++ go a
    go (Core.Lam _ e) = go e
    go (Core.Let (Core.NonRec _ r) b) = go r ++ go b
    go (Core.Let (Core.Rec ps) b) = concatMap (go . snd) ps ++ go b
    go (Core.Case s _ _ alts) = go s ++ concatMap (\(Core.Alt _ _ r) -> go r) alts
    go (Core.Cast e co) = go e ++ coTyCons includeApp co
    go (Core.Tick _ e) = go e
    go (Core.Coercion co) = coTyCons includeApp co
    go (Core.Pack _ _ e) = go e
    go (Core.Unpack _ _ s b) = go s ++ go b
    go _ = []

-- | Collect 'R.AxiomCo' rule type constructors occurring inside a Core expression.
exprCoRuleTyCons :: Core.CoreExpr -> [TyCon]
exprCoRuleTyCons = exprCoTyCons False

-- | Closed fixed-point combinator for a single-recursive shared helper.
mkSingleFixCombinator :: Ty -> (Ty, Expr)
mkSingleFixCombinator ty =
    let openTy = TPi ModeP Specified TMultMany ty (shiftTy Zero ty)
        fixComb = ELamR ModeP Specified TMultMany openTy (EFix ty (EApp (EVar (Succ Zero)) (EVar Zero)))
     in (openTy, fixComb)

-- | Curried method types and closed fixed-point combinator for a computational recursive group.
mkGroupCombinator :: Int -> [Ty] -> [Ty] -> ([Ty], Expr)
mkGroupCombinator d tys depTys = (mCurriedTys, mkGroup)
  where
    n = length tys
    m = length depTys
    groupTy = TCon (nat d)
    tags = map (const TagTm) tys
    mCurriedTys =
        [ foldr (\dt acc -> TPi ModeP Specified TMultMany dt (shiftTy Zero acc)) (TPi ModeP Specified TMultMany groupTy (shiftTy Zero t)) depTys
        | t <- tys
        ]
    fixBody =
        EFix
            groupTy
            ( ECon
                (nat d)
                Zero
                []
                tags
                []
                []
                [ EApp
                    (foldl EApp (EVar (nat (m + n - j))) [EVar (nat (m - r)) | r <- [0 .. m - 1]])
                    (EVar Zero)
                | j <- [0 .. n - 1]
                ]
            )
    mkGroup = foldr (ELamR ModeP Specified TMultMany) (foldr (ELamR ModeP Specified TMultMany) fixBody depTys) mCurriedTys

{- | Translate one open group method body with only the group members it actually
references in scope as 'BVar's, unpacking only those members once at entry.
-}
trOpenGroupMethod :: Ty -> [Id] -> [Ty] -> [Ty] -> [Bnd] -> Core.CoreExpr -> M (Expr, [Int])
trOpenGroupMethod groupTy ids tys depTys depEnv rhsCore = do
    let varSet = Set.fromList (exprAllVarNames rhsCore)
    tcFuns <- mapM (sourceFun depEnv) (nub (exprTyCons rhsCore))
    let tcSet = Set.fromList [idName f | Just f <- tcFuns]
        usedSet = Set.union varSet tcSet
        usedIdxs = [k | (k, v) <- zip [0 ..] ids, idName v `Set.member` usedSet]
        usedBnds = reverse [BVar (ids !! k) | k <- usedIdxs]
        usedTys = [tys !! k | k <- usedIdxs]
    rhs <- trExpr (usedBnds ++ (BAnon : depEnv)) rhsCore
    let innerLam = foldr (ELamR ModeP Specified TMultMany) rhs usedTys
        applied = foldl EApp innerLam [projectGroup (EVar Zero) tys k | k <- usedIdxs]
        openMethod = foldr (ELamR ModeP Specified TMultMany) (ELamR ModeP Specified TMultMany groupTy applied) depTys
    pure (openMethod, usedIdxs)

-- | Collect source-table function names referenced by user datatype/newtype declarations mentioned in @tcs@.
sigBlockedFuns :: [Bnd] -> [TyCon] -> M (Set.Set Name)
sigBlockedFuns env tcs = do
    let declTcs = nub [tc | tc <- tcs, isAlgTyCon tc, not (isTypeFamilyTyCon tc)]
        slotTys tc
            | isNewTyCon tc = [newTyConInstRhs tc (map R.TyVarTy (tyConTyVars tc))]
            | otherwise =
                concatMap
                    ( \dc ->
                        let (_, _, eqs, theta, fields, _) = dataConFullSig dc
                            exTys = map varType (dataConExTyCoVars dc)
                            proofTys = maybe (map eqSpecType eqs) snd (dataConGadtProof_maybe dc)
                            retProofTys = map varType (dataConRetainedResultProofs dc)
                         in exTys ++ proofTys ++ retProofTys ++ theta ++ map R.scaledThing fields
                    )
                    (tyConDataCons tc)
        innerTcs = concatMap (nonDetEltsUniqSet . tyConsOfType) (concatMap slotTys declTcs)
    funs <- mapM (sourceFun env) (nub innerTcs)
    let direct = [idName f | Just f <- funs]
    M $ \st -> Right (closeDeps st (Set.fromList direct), st)
  where
    closeDeps st acc =
        let expandDef sd =
                sdKey sd : sdDeps sd ++ case sdKind sd of
                    SKGroupMember sg _ -> sgKey sg : sgTypeDeps sg ++ sgBodyDeps sg ++ map idName (sgIds sg)
                    SKGroupTuple sg -> sgTypeDeps sg ++ sgBodyDeps sg ++ map idName (sgIds sg)
                    _ -> []
            expand nm =
                maybe [] expandDef (Map.lookup nm (stSharedDefs st))
                    ++ maybe [] expandDef (Map.lookup nm (stSharedGroups st))
            next = Set.union acc (Set.fromList (concatMap expand (Set.toList acc)))
         in if Set.size next == Set.size acc then acc else closeDeps st next

-- | Canonical sharing key of a 'SharedDef' (groups collapse every member to the group tuple key).
canonSharedKey :: SharedDef -> Name
canonSharedKey sd = case sdKind sd of
    SKGroupMember sg _ -> sgKey sg
    _ -> sdKey sd

-- | Expand a list of canonical keys in topological order (dependencies before dependents).
topoSharedDefs :: Map.Map Name SharedDef -> Map.Map Name SharedDef -> [Name] -> [SharedDef]
topoSharedDefs defs groups roots = reverse (snd (foldl visit (Set.empty, []) roots))
  where
    canonOf k = case Map.lookup k defs of
        Just sd -> canonSharedKey sd
        Nothing -> k
    lookupCanon k = case Map.lookup k groups of
        Just sd -> Just sd
        Nothing -> Map.lookup k defs
    visit st@(seen, acc) k0 =
        let k = canonOf k0
         in if k `Set.member` seen
                then st
                else case lookupCanon k of
                    Nothing -> (Set.insert k seen, acc)
                    Just sd ->
                        let seen1 = Set.insert k seen
                            (seen2, acc2) = foldl visit (seen1, acc) (sdDeps sd)
                         in (seen2, sd : acc2)

-- | Look up a canonical recursive definition (group tuple or single-recursive function).
lookupSharedCanon :: St -> Name -> Maybe SharedDef
lookupSharedCanon st k = case Map.lookup k (stSharedGroups st) of
    Just sd -> Just sd
    Nothing -> Map.lookup k (stSharedDefs st)

-- | Build a binder for a closed 'SharedDef' (with zero type parameters) in an environment.
sharedBndClosed :: SharedDef -> Bnd
sharedBndClosed sd = case sdKind sd of
    SKGroupTuple sg -> BGroup (sgDecl sg) (zip (sgIds sg) (sgParamTys sg))
    _ -> BVar (sdId sd)

-- | Whether a member or single-recursive key in 'stSharedDefs' is eligible as a shared dependency.
usableMemberDep :: St -> Set.Set Name -> Name -> Maybe SharedDef
usableMemberDep st blocked k = do
    sd <- Map.lookup k (stSharedDefs st)
    let canon = canonSharedKey sd
    guard (not (canon `Set.member` blocked))
    guard (isClosedTy (sdTy sd))
    case sdKind sd of
        SKNonRec _ -> Nothing
        SKGroupMember sg _ -> do
            guard (null (sgTypeDeps sg) && not (null (sgOpenMethods sg)))
            Just sd
        SKGroupTuple _ -> Nothing
        SKSingleRec{} -> Just sd

-- | Whether a canonical recursive key (group tuple or single-recursive function) is eligible as a shared dependency.
usableCanonDep :: St -> Set.Set Name -> Name -> Maybe SharedDef
usableCanonDep st blocked k = do
    sd <- lookupSharedCanon st k
    let canon = canonSharedKey sd
    guard (not (canon `Set.member` blocked))
    guard (isClosedTy (sdTy sd))
    case sdKind sd of
        SKNonRec _ -> Nothing
        SKGroupMember _ _ -> Nothing
        SKGroupTuple sg -> do
            guard (null (sgTypeDeps sg) && not (null (sgOpenMethods sg)))
            Just sd
        SKSingleRec{} -> Just sd

-- | Collect candidate helper 'Id's referenced in a list of types and expressions.
collectHelperIds :: [Bnd] -> [R.Type] -> [Core.CoreExpr] -> M [Id]
collectHelperIds env tys exprs = do
    let tcNames = nub (concatMap (nonDetEltsUniqSet . tyConsOfType) tys ++ concatMap exprTyCons exprs ++ concatMap (exprCoTyCons True) exprs)
        varNames = nub (concatMap exprAllVarNames exprs)
    fromTcs <- mapM (sourceFun env) tcNames
    fromVars <- M $ \st ->
        let lookupVar nm =
                case find (\case BDef f _ _ -> idName f == nm; BDefGroup f _ _ _ _ _ -> idName f == nm; _ -> False) env of
                    Just (BDef f _ _) -> Just f
                    Just (BDefGroup f _ _ _ _ _) -> Just f
                    _ -> case Map.lookup nm (stLocalDefs st) of
                        Just (f, _, _) -> Just f
                        Nothing -> case Map.lookup nm (extIds (stExt st)) of
                            Just v
                                | isJust (isDataConId_maybe v) -> Nothing
                                | isJust (sourceTableId_maybe v) -> Just v
                                | Just modl <- nameModule_maybe nm
                                , Just grp <- Map.lookup modl (stExternalGroups st)
                                , Map.member nm grp ->
                                    Just v
                                | Just rhs <- Core.maybeUnfoldingTemplate (realIdUnfolding v)
                                , nm `elem` exprAllVarNames rhs ->
                                    Just v
                            _ -> Nothing
         in Right ([v | nm <- varNames, Just v <- [lookupVar nm]], st)
    let allIds = [v | Just v <- fromTcs] ++ fromVars
        dedup [] _ = []
        dedup (v : vs) seen
            | idName v `Set.member` seen = dedup vs seen
            | otherwise = v : dedup vs (Set.insert (idName v) seen)
    pure (dedup allIds Set.empty)

-- | Ensure that a closed imported or local helper has a cached 'SharedDef'.
ensureShared :: [Bnd] -> Id -> M (Maybe SharedDef)
ensureShared env v = do
    let nm = idName v
    st0 <- M (\s -> Right (s, s))
    case Map.lookup nm (stSharedDefs st0) of
        Just sd -> pure (Just sd)
        Nothing
            | nm `Set.member` stSharedFailed st0 -> pure Nothing
            | nm `elem` stSeen st0 -> pure Nothing
            | Just (_, BVar _) <- bndOf v env -> pure Nothing
            | Just (_, BUpDef{}) <- bndOf v env -> pure Nothing
            | Just (_, BGroup _ _) <- bndOf v env -> pure Nothing
            | otherwise -> case bndOf v env of
                Just (_, BDefGroup{}) -> pure Nothing
                Just (_, BDef f rhs isRec) -> ensureSharedLocalDef env f rhs isRec
                _ -> case Map.lookup nm (stLocalDefs st0) of
                    Just (f, rhs, isRec) -> ensureSharedLocalDef env f rhs isRec
                    Nothing -> ensureSharedExt v

-- | Build and cache a closed 'SharedDef' for a local single definition.
ensureSharedLocalDef :: [Bnd] -> Id -> Core.CoreExpr -> Bool -> M (Maybe SharedDef)
ensureSharedLocalDef env f rhs isRec = do
    let nm = idName f
    st0 <- M (\s -> Right (s, s))
    case Map.lookup nm (stSharedDefs st0) of
        Just sd -> pure (Just sd)
        Nothing
            | nm `Set.member` stSharedFailed st0 || nm `elem` stSeen st0 -> pure Nothing
            | not (isLiftedTypeKind (typeKind (idType f)))
                || not (null (exprCoRuleTyCons rhs)) ->
                markFailed nm >> pure Nothing
            | otherwise -> do
                res <- tryM (buildSharedSingle env f rhs isRec)
                case res of
                    Right sd -> do
                        M (\s -> Right ((), s{stSharedDefs = Map.insert nm sd (stSharedDefs s)}))
                        pure (Just sd)
                    Left _ -> do
                        when (null (stSeen st0)) (markFailed nm)
                        pure Nothing

-- | Build and cache a closed 'SharedDef' for an imported identifier or its recursive group.
ensureSharedExt :: Id -> M (Maybe SharedDef)
ensureSharedExt v = do
    let nm = idName v
    st0 <- M (\s -> Right (s, s))
    case Map.lookup nm (stSharedDefs st0) of
        Just sd -> pure (Just sd)
        Nothing
            | nm `Set.member` stSharedFailed st0 || nm `elem` stSeen st0 -> pure Nothing
            | Just modl <- nameModule_maybe nm
            , Just pairs <- Map.lookup modl (stExternalGroups st0) >>= Map.lookup nm -> do
                if any ((`elem` stSeen st0) . idName . fst) pairs
                    then pure Nothing
                    else do
                        res <- tryM (buildSharedExtGroup v pairs)
                        case res of
                            Right sd -> pure (Just sd)
                            Left _ -> do
                                when (null (stSeen st0)) (mapM_ (markFailed . idName . fst) pairs)
                                pure Nothing
            | otherwise -> do
                mrhs <- lookupExtUnfolding v
                case mrhs of
                    Nothing -> markFailed nm >> pure Nothing
                    Just rhs -> do
                        let isRec =
                                nm `elem` exprAllVarNames rhs
                                    || maybe False (`elem` exprTyCons rhs) (sourceTableId_maybe v)
                        if not (isLiftedTypeKind (typeKind (idType v)))
                            || not (null (exprCoRuleTyCons rhs))
                            then markFailed nm >> pure Nothing
                            else do
                                res <- tryM (buildSharedSingle [] v rhs isRec)
                                case res of
                                    Right sd -> do
                                        M (\s -> Right ((), s{stSharedDefs = Map.insert nm sd (stSharedDefs s)}))
                                        pure (Just sd)
                                    Left _ -> do
                                        when (null (stSeen st0)) (markFailed nm)
                                        pure Nothing

markFailed :: Name -> M ()
markFailed nm = M (\s -> Right ((), s{stSharedFailed = Set.insert nm (stSharedFailed s)}))

-- | Whether a translated type has no free variables.
isClosedTy :: Ty -> Bool
isClosedTy t = isJust (I.elaborateTy Zero Zero t)

-- | Whether a translated type is closed inside @k@ binders.
isScopedTy :: Int -> Ty -> Bool
isScopedTy k t = let n = nat k in isJust (I.elaborateTy n n t)

-- | Build a compact closed 'SharedDef' for a helper that transitively depends on at least one shared group.
buildSharedSingle :: [Bnd] -> Id -> Core.CoreExpr -> Bool -> M SharedDef
buildSharedSingle outerEnv f rhs isRec = withSeen (idName f) $ do
    let localDefEnv = [b | b <- outerEnv, case b of BDef{} -> True; BDefGroup _ _ _ _ _ (Just _) -> True; _ -> False]
    ty <- trTy localDefEnv (idType f)
    unless (isClosedTy ty) $ failM "open type in shared helper"
    candIds <- collectHelperIds outerEnv [] [rhs]
    let candIds' = filter ((/= idName f) . idName) candIds
    depMbs <- mapM (fmap (either (const Nothing) id) . tryM . ensureShared outerEnv) candIds'
    st1 <- M (\s -> Right (s, s))
    blocked <- sigBlockedFuns outerEnv (nonDetEltsUniqSet (tyConsOfType (idType f)) ++ exprTyCons rhs)
    let rawKeys = expandRecKeys (stSharedDefs st1) [sdKey sd | Just sd <- depMbs]
        directDeps = [sd | k <- rawKeys, Just sd <- [usableCanonDep st1 blocked k]]
    -- Only share single functions that transitively depend on a mutually recursive group.
    when (null directDeps) $ failM "no shared group dependency"
    let depEnv = reverse (map sharedBndClosed directDeps) ++ localDefEnv
        depPairs = [(sdTy d, sdClosed d) | d <- directDeps]
    (kind, closed) <-
        if isRec
            then do
                body <- trBinderRhs (BVar f : depEnv) f rhs
                let openLam = ELamR ModeP Specified TMultMany ty body
                    openClosed = wrapAppLams depPairs openLam
                    (_, fixComb) = mkSingleFixCombinator ty
                    closedE = EApp fixComb openClosed
                pure (SKSingleRec openLam openClosed, closedE)
            else do
                body <- trBinderRhs depEnv f rhs
                let closedE = wrapAppLams depPairs body
                pure (SKNonRec body, closedE)
    unless (reflect closed == TTm closed && isJust (I.elaborateE Zero Zero closed)) $
        failM "non-closed or canonical shared helper"
    pure
        SharedDef
            { sdKey = idName f
            , sdId = f
            , sdTy = ty
            , sdDeps = map sdKey directDeps
            , sdClosed = closed
            , sdKind = kind
            }

-- | Build a compact closed 'SharedDef' for an imported computational mutually recursive group.
buildSharedExtGroup :: Id -> [(Id, Core.CoreExpr)] -> M SharedDef
buildSharedExtGroup root pairs = case map fst pairs of
    [] -> failM "empty imported recursive group"
    ids@(firstId : _) -> do
        let key = idName firstId
            hasSourceTable = any (isJust . sourceTableId_maybe) ids
            hasBodyAxioms = not (null (concatMap (exprCoRuleTyCons . snd) pairs))
        unless (hasSourceTable && not hasBodyAxioms) $
            failM "non-computational imported recursive group"
        unless (all (null . fst . splitForAllTyCoVars . idType) ids) $
            failM "polymorphic imported recursive group"
        unless (all (isLiftedTypeKind . typeKind . idType) ids) $
            failM "unlifted field in an imported recursive group"
        oldSeen <- M (\s -> Right (stSeen s, s))
        M (\s -> Right ((), s{stSeen = key : oldSeen}))
        res <- tryM $ do
            bodyCandIds <- collectHelperIds [] [] (map snd pairs)
            let selfSet = Set.fromList (map idName ids)
                filt = filter (\v -> not (idName v `Set.member` selfSet))
            bodyDepMbs <- mapM (fmap (either (const Nothing) id) . tryM . ensureShared []) (filt bodyCandIds)
            st1 <- M (\s -> Right (s, s))
            blocked <- sigBlockedFuns [] (concatMap (nonDetEltsUniqSet . tyConsOfType . idType) ids ++ concatMap (exprTyCons . snd) pairs)
            let rawKeys = expandRecKeys (stSharedDefs st1) [sdKey sd | Just sd <- bodyDepMbs]
                bodyDeps = [sd | k <- rawKeys, Just sd <- [usableCanonDep st1 blocked k]]
                bodyDepKeys = map sdKey bodyDeps
            sgParamTys <- mapM (trTy [] . idType) ids
            unless (all isClosedTy sgParamTys) $
                failM "open type in an imported recursive group"
            curMod <- M (\s -> Right (stModuleName s, s))
            let extMod = nameModOf curMod (idName firstId)
                grpKey = DKGroup extMod (sort (map getOccString ids))
            d <- reuseOrAllocDecl grpKey (MkDecl [] [MkCon (map (SField TMultMany) sgParamTys)])
            let depEnv = reverse (map sharedBndClosed bodyDeps)
                depTys = map sdTy bodyDeps
                groupTy = TCon (nat d)
                members = zip ids sgParamTys
                (_, mkGroup) = mkGroupCombinator d sgParamTys depTys
            openMethods <- mapM (trOpenGroupMethod groupTy ids sgParamTys depTys depEnv . snd) pairs
            let closedTuple = foldl EApp (foldl EApp mkGroup (map fst openMethods)) (map sdClosed bodyDeps)
            unless (reflect closedTuple == TTm closedTuple && isJust (I.elaborateE Zero Zero closedTuple)) $
                failM "non-closed imported recursive group"
            let sg = SharedGroup key d [] bodyDepKeys ids sgParamTys openMethods
                tupleDef = SharedDef key firstId groupTy bodyDepKeys closedTuple (SKGroupTuple sg)
                memberDefs =
                    [ ( idName v
                      , SharedDef
                            (idName v)
                            v
                            t
                            [key]
                            (projectGroup closedTuple sgParamTys j)
                            (SKGroupMember sg j)
                      )
                    | (j, (v, t)) <- zip [0 ..] members
                    ]
                projections = Map.fromList [(idName v, projectGroup closedTuple sgParamTys j) | (j, v) <- zip [0 ..] ids]
            M $ \s ->
                Right
                    ( ()
                    , s
                        { stSharedDefs = Map.union (Map.fromList memberDefs) (stSharedDefs s)
                        , stSharedGroups = Map.insert key tupleDef (stSharedGroups s)
                        , stExternalMembers = Map.union projections (stExternalMembers s)
                        }
                    )
            pure (fromMaybe tupleDef (Map.lookup (idName root) (Map.fromList memberDefs)))
        M (\s -> Right ((), s{stSeen = oldSeen}))
        either failM pure res

{- Note [Sharing imported proof groups]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Imported mutually recursive proof groups use source-table axioms in their
bodies and mention computational helper tables in their types, so
'buildSharedExtGroup' skips them. Inlining an unshared copy via
'inlineExternalGroup' embeds the closed computational tables inside every
member type, every axiom step, and every call site.

To keep both 'Sig' and caller bindings compact without changing the kernel:

  1. Parameterize the synthetic tuple declaration over the closed shared
     helper tables that occur in the member types ('epgTypeDeps').
  2. Translate the group once in the empty context with
     'withSharedGroupWrapper', producing a closed tuple 'epgClosed' that
     shares its computational helpers and nested proof groups internally.
  3. Inside a caller wrapper ('withSharedWrapper' or 'withSharedGroupWrapper'),
     discover reachable imported proof groups (directly or through
     non-recursive external unfoldings) and bind each group once with 'ELet',
     casting 'epgClosed' via 'CoCon' from closed helper tables to the wrapper's
     in-scope helper variables. Every call site inside the caller then projects
     from that single 'BGroup' binder instead of re-embedding the group.
-}

{- | Collect representative 'Id's of imported proof groups reachable from @exprs@
(including through non-recursive external unfoldings) that do not appear as
source-table heads in @tys@ or axiom coercions.
-}
collectExtProofGroupIds :: [Bnd] -> Set.Set Name -> [R.Type] -> [Core.CoreExpr] -> M [Id]
collectExtProofGroupIds env excludeNames tys exprs = do
    let typeTcs = Set.fromList (map tyConName (concatMap (nonDetEltsUniqSet . tyConsOfType) tys))
        axiomTcs = Set.fromList (map tyConName (concatMap exprCoRuleTyCons exprs))
        blockedTcs = Set.union typeTcs axiomTcs
        boundNames =
            Set.fromList $
                concatMap
                    ( \case
                        BVar w -> [idName w]
                        BPrimVar w -> [idName w]
                        BPackage w -> [idName w]
                        BCaseDef w _ -> [idName w]
                        BUnitJoin w -> [idName w]
                        BDef w _ _ -> [idName w]
                        BUpDef w _ _ -> [idName w]
                        BGroup _ ms -> map (idName . fst) ms
                        BDefGroup w _ _ _ _ _ -> [idName w]
                        _ -> []
                    )
                    env
    M $ \st ->
        let extMap = extIds (stExt st)
            localMap = stLocalDefs st
            sharedMap = stSharedDefs st
            extGroups = stExternalGroups st
            seenStack = Set.fromList (stSeen st)
            skip = Set.unions [excludeNames, boundNames, seenStack]
            -- Memoized per-Name reachability to external recursive group representatives.
            reachOf cache nm = case Map.lookup nm cache of
                Just reps -> (reps, cache)
                Nothing ->
                    let (reps, _) = dfs Set.empty Set.empty [] [nm]
                     in (reps, Map.insert nm reps cache)
            dfs _ _ acc [] = (reverse acc, ())
            dfs seen seenG acc (x : xs)
                | x `Set.member` seen || Map.member x localMap || Map.member x sharedMap =
                    dfs seen seenG acc xs
                | otherwise =
                    let seen' = Set.insert x seen
                     in case nameModule_maybe x >>= (`Map.lookup` extGroups) >>= Map.lookup x of
                            Just ((firstId, _) : _) ->
                                let gKey = idName firstId
                                 in if gKey `Set.member` seenG || Map.member gKey sharedMap
                                        then dfs seen' seenG acc xs
                                        else dfs seen' (Set.insert gKey seenG) (firstId : acc) xs
                            _ -> case Map.lookup x extMap >>= Core.maybeUnfoldingTemplate . realIdUnfolding of
                                Just body -> dfs seen' seenG acc (exprAllVarNames body ++ xs)
                                Nothing -> dfs seen' seenG acc xs
            eligible firstId =
                let gKey = idName firstId
                    ids = maybe [firstId] (map fst) (nameModule_maybe gKey >>= (`Map.lookup` extGroups) >>= Map.lookup gKey)
                    tcBlocked = any (maybe False ((`Set.member` blockedTcs) . tyConName) . sourceTableId_maybe) ids
                    inSkip = any ((`Set.member` skip) . idName) ids
                 in not tcBlocked && not inSkip && not (Map.member gKey sharedMap)
            step (cache, seenG, found) nm
                | nm `Set.member` skip || Map.member nm localMap || Map.member nm sharedMap =
                    (cache, seenG, found)
                | Nothing <- Map.lookup nm extMap =
                    (cache, seenG, found)
                | Just v <- Map.lookup nm extMap
                , isJust (isDataConId_maybe v) =
                    (cache, seenG, found)
                | otherwise =
                    let (reps, cache') = reachOf cache nm
                        addRep (sg, acc) r
                            | idName r `Set.member` sg || not (eligible r) = (sg, acc)
                            | otherwise = (Set.insert (idName r) sg, r : acc)
                        (seenG', found') = foldl addRep (seenG, found) reps
                     in (cache', seenG', found')
            (reach', _, revFound) = foldl step (stExtProofReach st, Set.empty, []) (concatMap exprAllVarNames exprs)
         in Right (reverse revFound, st{stExtProofReach = reach'})

-- | Build and cache a compact parameterized 'ExtProofGroup' for an imported recursive group.
ensureExtProofGroup :: Id -> M (Maybe ExtProofGroup)
ensureExtProofGroup v = do
    let nm = idName v
    st0 <- M (\s -> Right (s, s))
    case Map.lookup nm (stExtProofGroups st0) of
        Just epg -> pure (Just epg)
        Nothing
            | nm `Set.member` stExtProofFailed st0
                || Map.member nm (stSharedDefs st0)
                || nm `elem` stSeen st0 ->
                pure Nothing
            | Just modl <- nameModule_maybe nm
            , Just pairs@((firstId, _) : _) <- Map.lookup modl (stExternalGroups st0) >>= Map.lookup nm -> do
                let ids = map fst pairs
                    key = idName firstId
                    hasSourceTable = any (isJust . sourceTableId_maybe) ids
                    hasBodyAxioms = not (null (concatMap (exprCoRuleTyCons . snd) pairs))
                if any ((`elem` stSeen st0) . idName) ids
                    then pure Nothing
                    else
                        if hasSourceTable && not hasBodyAxioms
                            then do
                                _ <- tryM (ensureSharedExt v)
                                pure Nothing
                            else do
                                oldSeen <- M (\s -> Right (stSeen s, s))
                                M (\s -> Right ((), s{stSeen = key : oldSeen}))
                                res <- tryM (buildExtProofGroup key ids pairs)
                                M (\s -> Right ((), s{stSeen = oldSeen}))
                                case res of
                                    Right epg -> do
                                        let entries = Map.fromList [(idName u, epg) | u <- ids]
                                        M (\s -> Right ((), s{stExtProofGroups = Map.union entries (stExtProofGroups s)}))
                                        pure (Just epg)
                                    Left _ -> do
                                        when (null oldSeen) $
                                            M (\s -> Right ((), s{stExtProofFailed = Set.union (Set.fromList (map idName ids)) (stExtProofFailed s)}))
                                        pure Nothing
            | otherwise -> pure Nothing

{- | Check whether any variable reachable through external non-recursive unfoldings
hits a polymorphic imported recursive source-table group that 'inlineExt' cannot import.
-}
reachesPolyExtSourceGroup :: [Bnd] -> [Core.CoreExpr] -> M Bool
reachesPolyExtSourceGroup env exprs = M $ \st ->
    let extMap = extIds (stExt st)
        localMap = stLocalDefs st
        sharedMap = stSharedDefs st
        extMembers = stExternalMembers st
        extGroups = stExternalGroups st
        boundNames =
            Set.fromList $
                concatMap
                    ( \case
                        BVar w -> [idName w]
                        BPrimVar w -> [idName w]
                        BPackage w -> [idName w]
                        BCaseDef w _ -> [idName w]
                        BUnitJoin w -> [idName w]
                        BDef w _ _ -> [idName w]
                        BUpDef w _ _ -> [idName w]
                        BGroup _ ms -> map (idName . fst) ms
                        BDefGroup w _ _ _ _ _ -> [idName w]
                        _ -> []
                    )
                    env
        isPolySourceGroup pairs =
            let ids = map fst pairs
             in any (not . null . fst . splitForAllTyCoVars . idType) ids
                    && any (isJust . sourceTableId_maybe) ids
                    && null (concatMap (exprCoRuleTyCons . snd) pairs)
        dfs _ [] = False
        dfs seen (x : xs)
            | x `Set.member` seen
                || x `Set.member` boundNames
                || Map.member x localMap
                || Map.member x sharedMap
                || Map.member x extMembers =
                dfs seen xs
            | otherwise =
                let seen' = Set.insert x seen
                 in case nameModule_maybe x >>= (`Map.lookup` extGroups) >>= Map.lookup x of
                        Just pairs
                            | isPolySourceGroup pairs -> True
                            | otherwise -> dfs seen' (concatMap (exprAllVarNames . snd) pairs ++ xs)
                        Nothing -> case Map.lookup x extMap of
                            Just v
                                | isNothing (isDataConId_maybe v)
                                , Just body <- Core.maybeUnfoldingTemplate (realIdUnfolding v) ->
                                    dfs seen' (exprAllVarNames body ++ xs)
                            _ -> dfs seen' xs
     in Right (dfs Set.empty (concatMap exprAllVarNames exprs), st)

-- | Translate an imported proof group once, parameterized over its shared helper type dependencies.
buildExtProofGroup :: Name -> [Id] -> [(Id, Core.CoreExpr)] -> M ExtProofGroup
buildExtProofGroup key ids pairs = do
    unless (all (isLiftedTypeKind . typeKind . idType) ids) $
        failM "unlifted field in an imported proof group"
    polyHit <- reachesPolyExtSourceGroup [] (map snd pairs)
    when polyHit $
        failM "polymorphic imported recursive group"
    let selfSet = Set.fromList (map idName ids)
        filt = filter (\u -> not (idName u `Set.member` selfSet))
    typeCandIds <- collectHelperIds [] (map idType ids) []
    typeDepMbs <- mapM (fmap (either (const Nothing) id) . tryM . ensureShared []) (filt typeCandIds)
    st1 <- M (\s -> Right (s, s))
    blocked <- sigBlockedFuns [] (concatMap (nonDetEltsUniqSet . tyConsOfType . idType) ids ++ concatMap (exprTyCons . snd) pairs)
    let rawKeys = expandMemberKeys (stSharedDefs st1) (stSharedGroups st1) [sdKey sd | Just sd <- typeDepMbs]
        typeDeps = [sd | k <- rawKeys, Just sd <- [usableMemberDep st1 blocked k]]
        p = length typeDeps
        typeEnv = reverse (map sharedBndClosed typeDeps)
    sgParamTys <- mapM (trTy typeEnv . idType) ids
    unless (all (isScopedTy p) sgParamTys) $
        failM "open parameterized type in an imported proof group"
    curMod <- M (\s -> Right (stModuleName s, s))
    let extMod = nameModOf curMod key
        tag = "ext-proof:" ++ extMod ++ ":" ++ intercalate "+" (sort (map getOccString ids))
    d <- allocSynthDecl tag (MkDecl [KTy (sdTy td) | td <- typeDeps] [MkCon (mkFieldSlots sgParamTys)])
    wrapped <- withSharedGroupWrapper [] d typeDeps sgParamTys ids pairs
    unless (isJust (I.elaborateE Zero Zero wrapped)) $
        failM "non-closed imported proof group"
    pure
        ExtProofGroup
            { epgKey = key
            , epgDecl = d
            , epgTypeDeps = typeDeps
            , epgIds = ids
            , epgParamTys = sgParamTys
            , epgClosed = wrapped
            }

{- | Bind each imported proof group once via 'ELet' inside a sharing wrapper,
casting its closed parameters to the wrapper's in-scope shared variables.
-}
bindExtProofGroups :: [Bnd] -> [ExtProofGroup] -> M ([Bnd], Expr -> Expr)
bindExtProofGroups env0 epgs = foldM step (env0, id) (dedupBy epgKey epgs)
  where
    dedupBy _ [] = []
    dedupBy keyFn (x : xs) = x : dedupBy keyFn (filter ((/= keyFn x) . keyFn) xs)
    isCoRefl CoRefl{} = True
    isCoRefl _ = False
    step st@(curEnv, curWrap) epg
        | any (\case BGroup d _ -> d == epgDecl epg; _ -> False) curEnv = pure st
        | otherwise = do
            (typeArgs, coArgs) <- fmap unzip . forM (epgTypeDeps epg) $ \sd ->
                case sharedVarIndex sd curEnv of
                    Just valIdx
                        | valIdx > 0
                        , BSharedEq recipe <- curEnv !! (valIdx - 1) -> do
                            cToClosed <- sharedToClosedCo curEnv (valIdx - 1) recipe
                            pure (TVar (nat valIdx), CoSym cToClosed)
                    _ -> pure (TTm (sdClosed sd), CoRefl (TTm (sdClosed sd)))
            let d = epgDecl epg
                groupTyAtEnv = tConApp (nat d) typeArgs
                valAtEnv
                    | all isCoRefl coArgs = epgClosed epg
                    | otherwise = ECast (epgClosed epg) (CoCon (nat d) coArgs)
                tysAtEnv = map (substParams (revTys typeArgs)) (epgParamTys epg)
                membersAtEnv = zip (epgIds epg) tysAtEnv
            pure (BGroup d membersAtEnv : curEnv, \inner -> curWrap (ELet TMultMany groupTyAtEnv valAtEnv inner))

-- | Project one member from a cached 'ExtProofGroup' in a context without a sharing wrapper.
extProofProjection :: ExtProofGroup -> Id -> M Expr
extProofProjection epg v = do
    j <- maybe (failM "missing imported proof group member") pure (elemIndex (idName v) (map idName (epgIds epg)))
    let typeArgs = [TTm (sdClosed sd) | sd <- epgTypeDeps epg]
        tys = map (substParams (revTys typeArgs)) (epgParamTys epg)
    pure (projectGroup (epgClosed epg) tys j)

{- | Wrap an expression in a flat definitional sharing wrapper for all eligible closed helpers.
See Note [Flat definitional sharing wrappers].
-}
withSharedWrapper :: [Bnd] -> [R.Type] -> [Core.CoreExpr] -> ([Bnd] -> M Expr) -> M Expr
withSharedWrapper env tys exprs buildBody = do
    if not (all (isLiftedTypeKind . typeKind) tys)
        then buildBody env
        else do
            polyHit <- reachesPolyExtSourceGroup env exprs
            when polyHit $
                failM "polymorphic imported recursive group"
            candIds <- collectHelperIds env tys exprs
            depMbs <- mapM (fmap (either (const Nothing) id) . tryM . ensureShared env) candIds
            extProofIds <- collectExtProofGroupIds env Set.empty tys exprs
            epgMbs <- mapM ensureExtProofGroup extProofIds
            let epgs = [epg | Just epg <- epgMbs]
            if null depMbs && null epgs
                then buildBody env
                else do
                    st1 <- M (\s -> Right (s, s))
                    let allTcs = concatMap (nonDetEltsUniqSet . tyConsOfType) tys ++ concatMap exprTyCons exprs
                    blocked <- sigBlockedFuns env allTcs
                    let axiomTcs = nub (concatMap exprCoRuleTyCons exprs)
                    axiomFuns <- mapM (sourceFun env) axiomTcs
                    let axiomNames = Set.fromList [idName f | Just f <- axiomFuns]
                        alreadyBound nm = any (\case BVar w -> idName w == nm; BGroup _ ms -> any ((== nm) . idName . fst) ms; _ -> False) env
                        epgRoots = map canonSharedKey (concatMap epgTypeDeps epgs)
                        rootKeys =
                            [ k
                            | k <- nub (expandRecKeys (stSharedDefs st1) [sdKey sd | Just sd <- depMbs] ++ epgRoots)
                            , not (k `Set.member` blocked)
                            , not (alreadyBound k)
                            ]
                        ordered =
                            [ sd
                            | sd <- topoSharedDefs (stSharedDefs st1) (stSharedGroups st1) rootKeys
                            , not (sdKey sd `Set.member` blocked)
                            , not (alreadyBound (sdKey sd))
                            , case sdKind sd of
                                SKNonRec _ -> False
                                SKGroupMember _ _ -> False
                                SKGroupTuple sg -> null (sgTypeDeps sg) && not (null (sgOpenMethods sg))
                                _ -> isClosedTy (sdTy sd)
                            ]
                    if null ordered && null epgs
                        then buildBody env
                        else do
                            (env1, wrap1) <- if null ordered then pure (env, id) else buildWrapperLayers env axiomNames ordered
                            (env2, wrap2) <- bindExtProofGroups env1 epgs
                            wrap1 . wrap2 <$> buildBody env2

-- | Build a flat sharing wrapper around a local mutually recursive group body.
withSharedGroupWrapper :: [Bnd] -> Int -> [SharedDef] -> [Ty] -> [Id] -> [(Id, Core.CoreExpr)] -> M Expr
withSharedGroupWrapper env d typeDeps sgParamTys ids pairs = case ids of
    [] -> failM "empty recursive group"
    _ -> do
        let exprs = map snd pairs
            tys = map idType ids
        candIds <- collectHelperIds env tys exprs
        let selfSet = Set.fromList (map idName ids)
            candIds' = filter (\v -> not (idName v `Set.member` selfSet)) candIds
        depMbs <- mapM (fmap (either (const Nothing) id) . tryM . ensureShared env) candIds'
        extProofIds <- collectExtProofGroupIds env selfSet tys exprs
        epgMbs <- mapM ensureExtProofGroup extProofIds
        let epgs = [epg | Just epg <- epgMbs]
        st1 <- M (\s -> Right (s, s))
        let allTcs = concatMap (nonDetEltsUniqSet . tyConsOfType) tys ++ concatMap exprTyCons exprs
        blocked <- sigBlockedFuns env allTcs
        let axiomTcs = nub (concatMap exprCoRuleTyCons exprs)
        axiomFuns <- mapM (sourceFun env) axiomTcs
        let axiomNames = Set.fromList [idName f | Just f <- axiomFuns]
            alreadyBound nm = any (\case BVar w -> idName w == nm; BGroup _ ms -> any ((== nm) . idName . fst) ms; _ -> False) env
            epgRoots = map canonSharedKey (concatMap epgTypeDeps epgs)
            rootKeys =
                nub $
                    map canonSharedKey typeDeps
                        ++ [ k
                           | k <- expandRecKeys (stSharedDefs st1) [sdKey sd | Just sd <- depMbs] ++ epgRoots
                           , not (k `Set.member` blocked)
                           , not (alreadyBound k)
                           ]
            ordered =
                [ sd
                | sd <- topoSharedDefs (stSharedDefs st1) (stSharedGroups st1) rootKeys
                , not (sdKey sd `Set.member` blocked)
                , not (alreadyBound (sdKey sd))
                , case sdKind sd of
                    SKNonRec _ -> False
                    SKGroupMember _ _ -> False
                    SKGroupTuple sg -> null (sgTypeDeps sg) && not (null (sgOpenMethods sg))
                    _ -> isClosedTy (sdTy sd)
                ]
        (env1, wrap1) <- buildWrapperLayers env axiomNames ordered
        (env2, wrap2) <- bindExtProofGroups env1 epgs
        let lookupTypeArg td = case sharedVarIndex td env2 of
                Just i -> pure (TVar (nat i))
                Nothing -> pure (TTm (sdClosed td))
        typeArgs <- mapM lookupTypeArg typeDeps
        let groupTyAtEnv = tConApp (nat d) typeArgs
            fieldTysAtEnv = map (substParams (revTys typeArgs)) sgParamTys
        tysAtEnv <- mapM (trTy env2 . idType) ids
        sig <- currentSig
        let needBridge = tysAtEnv /= fieldTysAtEnv
        bridgeCos <-
            if not needBridge
                then pure []
                else forM (zip tysAtEnv fieldTysAtEnv) $ \(tVar, tField) ->
                    if tVar == tField
                        then pure (CoRefl tVar)
                        else case replaceGroupMembersCo sig env2 tVar of
                            Just (co, tRewritten) | tRewritten == tField -> pure co
                            _ -> failM "group wrapper member bridge failed"
        let n = length ids
            tysUnderFix = map (shiftTy Zero) tysAtEnv
            fieldTysUnderFix = map (shiftTy Zero) fieldTysAtEnv
            cosUnderFix = map (shiftCo Zero) bridgeCos
            tags = map (const TagTm) ids
            rhsEnv = reverse (map BVar ids) ++ (BAnon : env2)
            mkUnpacked k rhs
                | not needBridge =
                    ECase
                        TMultMany
                        (EVar Zero)
                        (tysUnderFix !! k)
                        [foldr (\(j, t) acc -> ELam ModeP TMultMany (shiftTyN j t) acc) rhs (zip [0 ..] tysUnderFix)]
                | otherwise =
                    let innerLam = foldr (\(j, t) acc -> ELamR ModeP Specified TMultMany (shiftTyN (n + j) t) acc) (shiftByE n n rhs) (zip [0 ..] tysUnderFix)
                        castArgs =
                            [ let raw = EVar (nat (n - 1 - j))
                                  coJ = cosUnderFix !! j
                               in case coJ of
                                    CoRefl _ -> raw
                                    _ -> ECast raw (CoSym (shiftCoN n coJ))
                            | j <- [0 .. n - 1]
                            ]
                        applied = foldl EApp innerLam castArgs
                        castRes = case cosUnderFix !! k of
                            CoRefl _ -> applied
                            coK -> ECast applied (shiftCoN n coK)
                     in ECase
                            TMultMany
                            (EVar Zero)
                            (fieldTysUnderFix !! k)
                            [foldr (\(j, t) acc -> ELam ModeP TMultMany (shiftTyN j t) acc) castRes (zip [0 ..] fieldTysUnderFix)]
        rawRhss <- mapM (trExpr rhsEnv . snd) pairs
        let rhss = zipWith mkUnpacked [0 ..] rawRhss
            groupBody = EFix groupTyAtEnv (ECon (nat d) Zero (map (shiftTy Zero) typeArgs) tags [] [] rhss)
        pure (wrap1 (wrap2 groupBody))

-- | Project member @j@ of a parameterized local recursive group inside a sharing wrapper.
buildSharedGroupProj :: [Bnd] -> Int -> [SharedDef] -> [Ty] -> Int -> M Expr
buildSharedGroupProj env d typeDeps sgParamTys j = do
    st1 <- M (\s -> Right (s, s))
    let envProj = replicate j BAnon ++ (BAnon : env)
        rootKeys = nub (map canonSharedKey typeDeps)
        ordered =
            [ sd
            | sd <- topoSharedDefs (stSharedDefs st1) (stSharedGroups st1) rootKeys
            , case sdKind sd of
                SKNonRec _ -> False
                SKGroupMember _ _ -> False
                SKGroupTuple sg -> null (sgTypeDeps sg) && not (null (sgOpenMethods sg))
                _ -> isClosedTy (sdTy sd)
            ]
    when (null ordered) $ failM "no shared dependencies for group projection"
    (envW, wrapW) <- buildWrapperLayers envProj Set.empty ordered
    let groupIdx = j + (length envW - length envProj)
    (typeArgs, coArgs) <- fmap unzip . forM typeDeps $ \sd ->
        case sharedVarIndex sd envW of
            Just valIdx
                | valIdx > 0
                , BSharedEq recipe <- envW !! (valIdx - 1) -> do
                    cToClosed <- sharedToClosedCo envW (valIdx - 1) recipe
                    pure (TVar (nat valIdx), CoSym cToClosed)
            _ -> failM "missing shared variable for group projection"
    let castGroup = ECast (EVar (nat groupIdx)) (CoCon (nat d) coArgs)
        tysAtVars = map (substParams (revTys typeArgs)) sgParamTys
    pure (wrapW (projectGroup castGroup tysAtVars j))

{- | Fold ordered 'SharedDef's into a flat value/equality prefix ('ELamR Specified' + 'ECoLam')
with outer 'CoRefl' applications, followed by flat pre-proved unfolding equalities ('BSharedUnfold').
-}
buildWrapperLayers :: [Bnd] -> Set.Set Name -> [SharedDef] -> M ([Bnd], Expr -> Expr)
buildWrapperLayers env0 neededAxioms ordered = do
    (env1a, lam1a, app1a, _, groupInfos) <- foldM pushFlat (env0, id, id, Map.empty, []) ordered
    let d1a = length env1a
        (envFlat, lam1b, app1b, fLvlMap) = foldl (pushGroupMembers d1a) (env1a, id, id, Map.empty) (reverse groupInfos)
        wrapFlat inner = app1a (lam1a (app1b (lam1b inner)))
        dBase = length env0
        dFlat = length envFlat
        flatRecipes = reverse (collectStage1Eqs (dFlat - dBase) 0 envFlat)
    sig <- currentSig
    -- Stage 2a (flat): prove v_G ~ fixAtVars once per needed EqGroup.
    (env2a, lam2a, app2a, gFixMap) <- foldM (pushGroupFix sig envFlat neededAxioms) (envFlat, id, id, Map.empty) flatRecipes
    -- Stage 2b (flat): prove v_f ~ rhs_j[v_f] once per needed function.
    (env2b, lam2b, app2b) <- foldM (pushUnfoldEqs sig dFlat env2a neededAxioms gFixMap fLvlMap) (env2a, id, id) flatRecipes
    -- Stage 2c (flat): prove the universally quantified applied equation
    -- forall x1..xm. Proxy r (f x1..xm) ~ forall x1..xm. Proxy r body
    -- once per BSharedUnfold function so unfoldSharedAxiom instantiates it
    -- with CoInst + CoNth instead of re-embedding and re-checking the full
    -- function body on every source-table axiom step.
    (env2c, lam2c, app2c) <- pushAppliedEqs env2a env2b
    pure (env2c, \body -> wrapFlat (app2a (lam2a (app2b (lam2b (app2c (lam2c body)))))))
  where
    collectStage1Eqs 0 _ _ = []
    collectStage1Eqs remN idx (BSharedEq recipe : rest) = (idx, recipe) : collectStage1Eqs (remN - 1) (idx + 1) rest
    collectStage1Eqs remN idx (_ : rest) = collectStage1Eqs (remN - 1) (idx + 1) rest
    collectStage1Eqs _ _ [] = []

    pushGroupFix sig envFlat needed st@(curEnv, curLam, curApp, gMap) (eqIdxAtFlat, EqGroup ids _ _ _ depTys _ _ gDef0 _ _)
        | any (\v -> idName v `Set.member` needed) ids =
            let n = length ids
                m = length depTys
                gIdxFlat = eqIdxAtFlat + 1
                gDefFlat = shiftEN (eqIdxAtFlat + 2) gDef0
             in case betaChain sig gDefFlat (n + m) of
                    Nothing -> pure st
                    Just (cBetaG, fixAtFlat) ->
                        let k = length curEnv - length envFlat
                            lhsFlat = TVar (nat gIdxFlat)
                            rhsFlat = reflect fixAtFlat
                            proofFlat = CoTrans (CoVar (nat eqIdxAtFlat)) cBetaG
                            lam' inner = curLam (ECoLam (shiftTyN k lhsFlat) (shiftTyN k rhsFlat) inner)
                            app' fn = ECoApp (curApp fn) proofFlat
                            gFixLvl = length curEnv
                            gEqLvl = length envFlat - 1 - eqIdxAtFlat
                         in pure (BAnon : curEnv, lam', app', Map.insert gEqLvl (gFixLvl, fixAtFlat) gMap)
    pushGroupFix _ _ _ st _ = pure st

    pushUnfoldEqs sig dFlat env2a needed gMap fLvlMap st (eqIdxAtFlat, recipe) = case recipe of
        EqSingleRec nm fTy _ openLvl openEqLvl _ openDepLvls openDef0 fixDef0
            | nm `Set.member` needed ->
                let d2a = length env2a
                    eqLvl = dFlat - 1 - eqIdxAtFlat
                    eqIdx2a = d2a - 1 - eqLvl
                    fIdx2a = eqIdx2a + 1
                    vF = EVar (nat fIdx2a)
                    openIdx = d2a - 1 - openLvl
                    openEqIdx = d2a - 1 - openEqLvl
                    vOpen = EVar (nat openIdx)
                    openTy = TPi ModeP Specified TMultMany fTy (shiftTy Zero fTy)
                    openDef2a = shiftEN (openEqIdx + 2) openDef0
                    instFix2a = shiftEN (eqIdx2a + 2) fixDef0
                    fixAtOpen = EFix fTy (EApp (EVar (nat (openIdx + 1))) (EVar Zero))
                    cToFix = CoTrans (CoVar (nat eqIdx2a)) (CoStep instFix2a fixAtOpen)
                    cFixStep = CoStep fixAtOpen (EApp vOpen fixAtOpen)
                    cBackVf = CoCall vOpen [CoSym cToFix]
                    openDepCount = length openDepLvls
                 in case betaChain sig openDef2a openDepCount of
                        Nothing -> pure st
                        Just (cOpenBeta, openLam2a) ->
                            let cOpenEq = if openDepCount == 0 then CoVar (nat openEqIdx) else CoTrans (CoVar (nat openEqIdx)) cOpenBeta
                                lamM = ELamR ModeP Specified TMultMany openTy (EApp (EVar Zero) (shiftE Zero vF))
                                cM1 = CoSym (CoStep (EApp lamM vOpen) (EApp vOpen vF))
                                cM2 = CoCall lamM [cOpenEq]
                                cM3 = CoStep (EApp lamM openLam2a) (EApp openLam2a vF)
                             in case stepExpr sig (EApp openLam2a vF) of
                                    Nothing -> pure st
                                    Just rhsAtVf ->
                                        let proof = chainTrans [cToFix, cFixStep, cBackVf, cM1, cM2, cM3, CoStep (EApp openLam2a vF) rhsAtVf]
                                         in pure (appendUnfold env2a st nm fTy (TVar (nat fIdx2a)) rhsAtVf proof)
        EqGroup ids@(firstId : _) tys d _ depTys mLvls _ _ depVarsAtG _ ->
            let gEqLvl = dFlat - 1 - eqIdxAtFlat
                fLvls = Map.findWithDefault [] (idName firstId) fLvlMap
             in case Map.lookup gEqLvl gMap of
                    Nothing -> pure st
                    Just (gFixLvl, fixAtFlat) ->
                        let d2a = length env2a
                            eqIdx2a = d2a - 1 - gEqLvl
                            gIdx2a = eqIdx2a + 1
                            gFixIdx2a = d2a - 1 - gFixLvl
                            vG = EVar (nat gIdx2a)
                            groupTy = TCon (nat d)
                            m = length depTys
                            fixAt2a = shiftEN (d2a - dFlat) fixAtFlat
                            depVars2a = map (shiftEN (eqIdx2a + 2)) depVarsAtG
                            peelApps 0 e = Just e
                            peelApps k (EApp f _) = peelApps (k - 1) f
                            peelApps _ _ = Nothing
                            neededMembers = [j | (j, v) <- zip [0 ..] ids, idName v `Set.member` needed]
                            addMember accSt j =
                                let (mVLvl, mEqLvl, lamJ, usedIdxs) = mLvls !! j
                                    (fVLvl, fEqLvl) = fLvls !! j
                                    fIdx = d2a - 1 - fVLvl
                                    fEqIdx = d2a - 1 - fEqLvl
                                    mIdx = d2a - 1 - mVLvl
                                    mEqIdx = d2a - 1 - mEqLvl
                                    vM = EVar (nat mIdx)
                                    mTy = TPi ModeP Specified TMultMany groupTy (shiftTy Zero (tys !! j))
                                    mCurriedTy = foldr (\dt acc -> TPi ModeP Specified TMultMany dt (shiftTy Zero acc)) mTy depTys
                                    projAt e = projectGroup e tys j
                                    projLam = ELamR ModeP Specified TMultMany groupTy (projectGroup (EVar Zero) (map (shiftTy Zero) tys) j)
                                    cGFix = CoVar (nat gFixIdx2a)
                                    cF0 = CoVar (nat fEqIdx)
                                    cP1 = CoSym (CoStep (EApp projLam vG) (projAt vG))
                                    cP2 = CoCall projLam [cGFix]
                                    cP3 = CoStep (EApp projLam fixAt2a) (projAt fixAt2a)
                                    appliedM = foldl EApp vM depVars2a
                                 in case joinCall sig (TTm (projAt fixAt2a)) (TTm (EApp appliedM fixAt2a)) of
                                        Nothing -> accSt
                                        Just cP4 ->
                                            let cP5 = CoCall appliedM [CoSym cGFix]
                                                lamApply =
                                                    ELamR
                                                        ModeP
                                                        Specified
                                                        TMultMany
                                                        mCurriedTy
                                                        (EApp (foldl EApp (EVar Zero) (map (shiftE Zero) depVars2a)) (shiftE Zero vG))
                                                cM1 = CoSym (CoStep (EApp lamApply vM) (EApp appliedM vG))
                                                cM2 = CoCall lamApply [CoVar (nat mEqIdx)]
                                                appliedLamJ = EApp (foldl EApp lamJ depVars2a) vG
                                                cM3 = CoStep (EApp lamApply lamJ) appliedLamJ
                                             in case betaChain sig appliedLamJ (m + 1) of
                                                    Nothing -> accSt
                                                    Just (cBeta1, unpackedAtG) ->
                                                        if null usedIdxs
                                                            then
                                                                let proof = chainTrans [cF0, cP1, cP2, cP3, cP4, cP5, cM1, cM2, cM3, cBeta1]
                                                                 in appendUnfold env2a accSt (idName (ids !! j)) (tys !! j) (TVar (nat fIdx)) unpackedAtG proof
                                                            else case peelApps (length usedIdxs) unpackedAtG of
                                                                Nothing -> accSt
                                                                Just innerLam ->
                                                                    let usedVars = [EVar (nat (d2a - 1 - fst (fLvls !! k))) | k <- usedIdxs]
                                                                        usedCos = [CoSym (CoVar (nat (d2a - 1 - snd (fLvls !! k)))) | k <- usedIdxs]
                                                                        cToVars = CoCall innerLam usedCos
                                                                        appliedInner = foldl EApp innerLam usedVars
                                                                     in case betaChain sig appliedInner (length usedIdxs) of
                                                                            Nothing -> accSt
                                                                            Just (cBeta2, rhsAtVf) ->
                                                                                let proof = chainTrans [cF0, cP1, cP2, cP3, cP4, cP5, cM1, cM2, cM3, cBeta1, cToVars, cBeta2]
                                                                                 in appendUnfold env2a accSt (idName (ids !! j)) (tys !! j) (TVar (nat fIdx)) rhsAtVf proof
                         in pure (foldl addMember st neededMembers)
        _ -> pure st

    appendUnfold envBase (curEnv, curLam, curApp) nm ty lhsBase rhsExprBase proofBase =
        let r = length curEnv - length envBase
            lhsHere = shiftTyN r lhsBase
            rhsExprHere = shiftEN r rhsExprBase
            lam' inner = curLam (ECoLam lhsHere (reflect rhsExprHere) inner)
            app' fn = ECoApp (curApp fn) proofBase
         in (BSharedUnfold nm ty rhsExprHere : curEnv, lam', app')

    -- Stage 1a (flat across all ordered groups): keep all outer ELamR/ECoLam
    -- binders inside one flat application spine so inner group applications do
    -- not expand the body's return-type kinding derivation across outer binders.
    pushFlat st@(env, curLam, curApp, wMap, gInfos) sd = case sdKind sd of
        SKSingleRec openLam openClosed -> do
            let nm = sdKey sd
                ty = sdTy sd
                (openTy, fixComb) = mkSingleFixCombinator ty
            (depVars, depTys, depLvls) <- lookupDepVars (length env) wMap (sdDeps sd)
            let openAtVars = wrapAppLams (zip depTys depVars) openLam
                openLamClosed = foldr (ELamR ModeP Specified TMultMany) openLam depTys
                openLvl = length env
                openEqLvl = openLvl + 1
                (env1, lam1, app1) = pushValAndEq env curLam curApp BAnon BAnon openTy openAtVars openClosed
                fixAtOpen = EApp fixComb (EVar (Succ Zero))
                recipe = EqSingleRec nm ty (sdClosed sd) openLvl openEqLvl openLamClosed depLvls openAtVars fixAtOpen
                fLvl = length env1
                (env2, lam2, app2) = pushValAndEq env1 lam1 app1 (BVar (sdId sd)) (BSharedEq recipe) ty fixAtOpen (sdClosed sd)
            pure (env2, lam2, app2, Map.insert nm fLvl wMap, gInfos)
        SKGroupTuple sg | null (sgTypeDeps sg) && not (null (sgOpenMethods sg)) -> do
            let d = sgDecl sg
                ids = sgIds sg
                tys = sgParamTys sg
                groupTy = TCon (nat d)
            (depVars, depTys, depLvls) <- lookupDepVars (length env) wMap (sgBodyDeps sg)
            let (mCurriedTys, mkGroup) = mkGroupCombinator d tys depTys
                bindMethod (eAcc, lAcc, aAcc, accLvls) (mTy, (lamJ, usedIdxs)) =
                    let vLvl = length eAcc
                        eqLvl = vLvl + 1
                        (e1, l1, a1) = pushValAndEq eAcc lAcc aAcc BAnon BAnon mTy lamJ lamJ
                     in (e1, l1, a1, (vLvl, eqLvl, lamJ, usedIdxs) : accLvls)
                (envM, lamM, appM, revLvls) = foldl bindMethod (env, curLam, curApp, []) (zip mCurriedTys (sgOpenMethods sg))
                mLvls = reverse revLvls
                depthM = length envM
                shiftM = depthM - length env
                depVarsAtM = map (shiftEN shiftM) depVars
                methodVarsAtM = [EVar (nat (depthM - 1 - vLvl)) | (vLvl, _, _, _) <- mLvls]
                defAtVarsG = foldl EApp (foldl EApp mkGroup methodVarsAtM) depVarsAtM
                gLvl = depthM
                recipe = EqGroup ids tys d (sdClosed sd) depTys mLvls [] defAtVarsG depVarsAtM depLvls
                members = zip ids tys
                (envG, lamG, appG) = pushValAndEq envM lamM appM (BGroup d members) (BSharedEq recipe) groupTy defAtVarsG (sdClosed sd)
                wMap' = Map.insert (sgKey sg) gLvl wMap
            pure (envG, lamG, appG, wMap', (sgKey sg, d, gLvl, tys, sdClosed sd, members) : gInfos)
        _ -> pure st

    -- Stage 1b (flat across all groups): project individual group members from
    -- their Stage 1a v_G binders inside lam1a so sdClosed is never duplicated.
    pushGroupMembers d1a (curEnv, curLam, curApp, fMap) (gKey, d, gLvl, tys, closedG, members) =
        let gIdx1a = d1a - 1 - gLvl
            bindMember (eAcc, lAcc, aAcc, lvlsAcc) (j, (v, t)) =
                let fVLvl = length eAcc
                    fEqLvl = fVLvl + 1
                    gIdxHere = fVLvl - 1 - gLvl
                    projAtCur = projectGroup (EVar (nat gIdxHere)) tys j
                    projAtEnv1a = projectGroup (EVar (nat gIdx1a)) tys j
                    projClosed = projectGroup closedG tys j
                    memRecipe = EqGroupMember (idName v) t d gLvl tys j projClosed
                    (e1, l1, a1) = pushValAndEq eAcc lAcc aAcc (BVar v) (BSharedEq memRecipe) t projAtCur projAtEnv1a
                 in (e1, l1, a1, (fVLvl, fEqLvl) : lvlsAcc)
            (envF, lamF, appF, revFLvls) = foldl bindMember (curEnv, curLam, curApp, []) (zip [0 ..] members)
         in (envF, lamF, appF, Map.insert gKey (reverse revFLvls) fMap)

    pushValAndEq curEnv curLam curApp valBnd eqBnd ty defAtVars defClosed =
        let lam' inner = curLam (ELamR ModeP Specified TMultMany ty (ECoLam (TVar Zero) (reflect (shiftE Zero defAtVars)) inner))
            app' fn = ECoApp (EApp (curApp fn) defClosed) (CoRefl (reflect defClosed))
         in (eqBnd : valBnd : curEnv, lam', app')

    lookupDepVars curDepth wMap depKeys = do
        st <- M (\s -> Right (s, s))
        fmap unzip3 . forM depKeys $ \k -> case lookupSharedCanon st k of
            Just d -> case Map.lookup k wMap of
                Just lvl -> pure (EVar (nat (curDepth - 1 - lvl)), sdTy d, Right lvl)
                Nothing -> pure (sdClosed d, sdTy d, Left (sdClosed d))
            Nothing -> failM "missing shared dependency"

{- Note [Pre-applied shared unfoldings]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A 'BSharedUnfold' equality relates a function variable @v_f@ to its lambda
body @\\x1 .. xm -> body@. Every call to 'unfoldSharedAxiom' previously
applied @v_f ~ \\x1 .. xm -> body@ at the call site and reduced the outer
@ELamR@ wrapper, the @m@ lambdas, and any leading @ELet@s via 'CoStep'.
Because 'CoStep' typechecks its right-hand expression in the kernel, each
source-table axiom use embedded and re-checked the full multi-branch body
of @f@ several times.

Stage 2c proves a single universally quantified equation per 'BSharedUnfold'
function in the wrapper prefix:

  forall (x1 :: k1) .. (xm :: km). Proxy r (v_f x1 .. xm)
    ~ forall (x1 :: k1) .. (xm :: km). Proxy r body'

using a zero-constructor polymorphic @Proxy@ datatype, 'CoAll', and 'CoCon'.
All beta and leading 'ELet' steps run once in the wrapper prefix. Each
source-table axiom use then instantiates the binder with 'CoInst' and
projects the payload with 'CoNth' (zero 'CoStep's through the full lambda
body), leaving only the case reduction on the concrete scrutinee whose
right-hand side is a single branch.
-}

-- | Lazily allocate a zero-constructor polymorphic proxy datatype @data Proxy (a :: Type) (x :: a)@.
ensureProxyDecl :: M Int
ensureProxyDecl = do
    st <- M (\s -> Right (s, s))
    case stProxyDecl st of
        Just d -> pure d
        Nothing -> do
            d <- reuseOrAllocDecl DKProxy (MkDecl [KType, KTy (TVar Zero)] [])
            M (\s -> Right (d, s{stProxyDecl = Just d}))

-- | Peel leading type and lifted term lambdas from a shared unfolding alongside its kernel type.
peelApplied :: Ty -> Expr -> ([AppliedArg], Ty, Expr)
peelApplied = go []
  where
    isPrim (TPrim _) = True
    isPrim _ = False
    go acc (TAll tmTy _ kTy bTy) (ETLam tmE kE body)
        | tmTy == tmE && kTy == kE = go (AppTyArg kTy : acc) bTy body
    go acc (TArr tmTy _ mpTy aTy bTy) (ELam tmE mpE aE body)
        | tmTy == tmE && mpTy == mpE && aTy == aE && not (isPrim aTy) = go (AppTmArg aTy : acc) (shiftTy Zero bTy) body
    go acc (TPi tmTy _ mpTy aTy bTy) (ELamR tmE _ mpE aE body)
        | tmTy == tmE && mpTy == mpE && aTy == aE && not (isPrim aTy) = go (AppTmArg aTy : acc) bTy body
    go acc ty e = (reverse acc, ty, e)

-- | Stage 2c: bind one universally quantified pre-applied equality per eligible 'BSharedUnfold'.
pushAppliedEqs :: [Bnd] -> [Bnd] -> M ([Bnd], Expr -> Expr, Expr -> Expr)
pushAppliedEqs env2a env2b = do
    let nUnfolds = length env2b - length env2a
    foldM addApplied (env2b, id, id) [nUnfolds - 1, nUnfolds - 2 .. 0]
  where
    isPrim (TPrim _) = True
    isPrim _ = False
    addApplied st@(curEnv, curLam, curApp) i = case env2b !! i of
        BSharedUnfold nm fTy rhsAtPush ->
            case findIndex (\case BVar w -> idName w == nm; _ -> False) env2b of
                Nothing -> pure st
                Just fIdx2b ->
                    let rhs2b = shiftEN (i + 1) rhsAtPush
                        (argSpecs, resTy, _) = peelApplied fTy rhs2b
                        m = length argSpecs
                     in if m == 0 || isPrim resTy
                            then pure st
                            else do
                                proxyD <- ensureProxyDecl
                                sig <- currentSig
                                let fAtBody = EVar (nat (fIdx2b + m))
                                    fTyAtBody = shiftTyN m fTy
                                    unfoldAtBody = CoVar (nat (i + m))
                                    rhsAtBody = shiftEN m rhs2b
                                    applyArgsAt offset headE = foldl step headE (zip [0 ..] argSpecs)
                                      where
                                        step acc (k, AppTyArg _) = ETApp acc (TVar (nat (m + offset - 1 - k)))
                                        step acc (k, AppTmArg _) = EApp acc (EVar (nat (m + offset - 1 - k)))
                                    lhsCall = applyArgsAt 0 fAtBody
                                    wrap = ELamR ModeP Specified TMultMany fTyAtBody (applyArgsAt 1 (EVar Zero))
                                    reduceChain 0 cur = ([], cur)
                                    reduceChain fuel cur = case stepExpr sig cur of
                                        Nothing -> ([], cur)
                                        Just nxt ->
                                            let (cs, final) = reduceChain (fuel - 1) nxt
                                             in (CoStep cur nxt : cs, final)
                                case stepExpr sig (EApp wrap rhsAtBody) of
                                    Nothing -> pure st
                                    Just unfolded0 ->
                                        let (cSteps, finalBody) = reduceChain (m + 16) unfolded0
                                         in if length cSteps < m
                                                then pure st
                                                else
                                                    let argKinds = [case a of AppTyArg k -> k; AppTmArg t -> KTy t | a <- argSpecs]
                                                        cBody =
                                                            chainTrans
                                                                ( [ CoSym (CoStep (EApp wrap fAtBody) lhsCall)
                                                                  , CoCall wrap [unfoldAtBody]
                                                                  , CoStep (EApp wrap rhsAtBody) unfolded0
                                                                  ]
                                                                    ++ cSteps
                                                                )
                                                        t1 = foldr (TAll ModeP unmatchableTy) (tConApp (nat proxyD) [resTy, TTm lhsCall]) argKinds
                                                        t2 = foldr (TAll ModeP unmatchableTy) (tConApp (nat proxyD) [resTy, reflect finalBody]) argKinds
                                                        proof = foldr (CoAll ModeP unmatchableTy) (CoCon (nat proxyD) [CoRefl resTy, cBody]) argKinds
                                                        r = length curEnv - length env2b
                                                        fLvl = length env2b - 1 - fIdx2b
                                                        lam' inner = curLam (ECoLam (shiftTyN r t1) (shiftTyN r t2) inner)
                                                        app' fn = ECoApp (curApp fn) proof
                                                     in pure (BSharedApplied nm fLvl argSpecs (shiftByE r m finalBody) : curEnv, lam', app')
        _ -> pure st

-- | Prove @v_h ~ sdClosed h@ from the flat 'BSharedEq' binders in scope.
sharedToClosedCo :: [Bnd] -> Int -> SharedEqRecipe -> M Co
sharedToClosedCo env eqIdx recipe = case recipe of
    EqSingleRec _ ty _ _ openEqLvl openLamClosed openDepLvls _ _ -> do
        let openEqIdx = curDepth - 1 - openEqLvl
            (_, fixComb) = mkSingleFixCombinator ty
        cOpen <-
            if null openDepLvls
                then pure (CoVar (nat openEqIdx))
                else do
                    depCos <- mapM depToClosed openDepLvls
                    pure (CoTrans (CoVar (nat openEqIdx)) (CoCall openLamClosed depCos))
        pure (CoTrans (CoVar (nat eqIdx)) (CoCall fixComb [cOpen]))
    EqGroup _ tys d _ depTys mLvls _ _ _ depLvls -> do
        let (_, mkGroup) = mkGroupCombinator d tys depTys
            mCos = [CoVar (nat (curDepth - 1 - mEqLvl)) | (_, mEqLvl, _, _) <- mLvls]
        depCos <- mapM depToClosed depLvls
        pure (CoTrans (CoVar (nat eqIdx)) (CoCall mkGroup (mCos ++ depCos)))
    EqGroupMember _ _ d gLvl tys j _ -> do
        let gIdx = curDepth - 1 - gLvl
            gEqIdx = curDepth - 1 - (gLvl + 1)
            vG = EVar (nat gIdx)
            groupTy = TCon (nat d)
            projLam = ELamR ModeP Specified TMultMany groupTy (projectGroup (EVar Zero) (map (shiftTy Zero) tys) j)
        (cG, closedG) <- case env !! gEqIdx of
            BSharedEq gr@EqGroup{} -> do
                c <- sharedToClosedCo env gEqIdx gr
                pure (c, eqGroupClosed gr)
            _ -> failM "missing group equality binder for shared member"
        pure $
            chainTrans
                [ CoVar (nat eqIdx)
                , CoSym (CoStep (EApp projLam vG) (projectGroup vG tys j))
                , CoCall projLam [cG]
                , CoStep (EApp projLam closedG) (projectGroup closedG tys j)
                ]
  where
    curDepth = length env
    depToClosed (Left closedE) = pure (CoRefl (TTm closedE))
    depToClosed (Right vLvl) =
        let dEqIdx = curDepth - 1 - (vLvl + 1)
         in case env !! dEqIdx of
                BSharedEq r -> sharedToClosedCo env dEqIdx r
                _ -> failM "missing shared equality binder for dependency"

-- | Cast a variable bound outside a sharing wrapper when its type mentions shared helpers.
bridgeEnvVar :: [Bnd] -> Int -> Var -> Expr -> M Expr
bridgeEnvVar env i w rawExpr =
    case collectAbove 0 (take i env) of
        [] -> pure rawExpr
        eqsAbove -> do
            let eqNames = Set.fromList (concatMap (\(_, r, _) -> recipeNames r) eqsAbove)
                wTy = varType w
                tcs = nonDetEltsUniqSet (tyConsOfType wTy)
                fvs = nonDetEltsUniqSet (tyCoVarsOfType wTy)
            tcFuns <- mapM (sourceFun env) tcs
            st <- M (\s -> Right (s, s))
            let directNames = [idName f | Just f <- tcFuns] ++ map idName fvs
                recNames = expandRecKeys (stSharedDefs st) directNames
                mentionsShared = any (`Set.member` eqNames) (directNames ++ recNames)
            if not mentionsShared
                then pure rawExpr
                else do
                    let envClosed = maskAbove i env
                    co <- trTyBridge envClosed env eqsAbove wTy
                    case co of
                        CoRefl _ -> pure rawExpr
                        _ -> pure (ECast rawExpr co)
  where
    collectAbove _ [] = []
    collectAbove idx (BSharedEq recipe : valBnd : rest) = (idx, recipe, valBnd) : collectAbove (idx + 2) rest
    collectAbove idx (_ : rest) = collectAbove (idx + 1) rest

    maskAbove 0 bs = bs
    maskAbove k (BSharedEq _ : _ : rest) | k >= 2 = BAnon : BAnon : maskAbove (k - 2) rest
    maskAbove k (b : rest) = b : maskAbove (k - 1) rest
    maskAbove _ [] = []

    recipeNames (EqSingleRec nm _ _ _ _ _ _ _ _) = [nm]
    recipeNames (EqGroup ids _ _ _ _ _ _ _ _ _) = map idName ids
    recipeNames (EqGroupMember nm _ _ _ _ _ _) = [nm]

-- | Build a nominal coercion relating the outer-scope translation of a type to its wrapper-scope translation.
trTyBridge :: [Bnd] -> [Bnd] -> [(Int, SharedEqRecipe, Bnd)] -> R.Type -> M Co
trTyBridge envC envO eqs t
    | Just t' <- coreView t = trTyBridge envC envO eqs t'
    | otherwise = do
        tC <- trTy envC t
        tO <- trTy envO t
        if tC == tO
            then pure (CoRefl tO)
            else case t of
                R.FunTy af m mult a r
                    | isKernelArrFlag af a ->
                        CoArr (trTermMode (Var.funTyTermMode af)) <$> trMatchFlag envO m <*> trTyBridge envC envO eqs mult <*> trTyBridge envC envO eqs a <*> trTyBridge envC envO eqs r
                R.DepFunTy vis b body -> do
                    cMult <- trTyBridge envC envO eqs (Var.idMult b)
                    cDom <- trTyBridge envC envO eqs (idType b)
                    cBod <- trTyBridge (BVar b : envC) (BVar b : envO) (shiftEqs eqs) body
                    let v = trRetVis vis
                        tm = trTermMode (Var.depFunTermMode vis)
                    case (cMult, cDom) of
                        (CoRefl mp, CoRefl a) -> pure (CoPi tm v v mp a cBod)
                        _ -> pure (CoPiD tm v v cMult cDom cBod)
                R.DepDictTy b body -> do
                    cMult <- trTyBridge envC envO eqs (Var.idMult b)
                    cDom <- trTyBridge envC envO eqs (idType b)
                    cBod <- trTyBridge (BVar b : envC) (BVar b : envO) (shiftEqs eqs) body
                    case (cMult, cDom) of
                        (CoRefl mp, CoRefl a) -> pure (CoPi ModeP Dictionary Dictionary mp a cBod)
                        _ -> pure (CoPiD ModeP Dictionary Dictionary cMult cDom cBod)
                R.ForAllTy m (Bndr tv fl) body | not (isCoVar tv) -> do
                    kC <- trKind envC (tyVarKind tv)
                    kO <- trKind envO (tyVarKind tv)
                    unless (kC == kO) $ failM "varying kind in wrapper type bridge"
                    CoAll (trTermMode (Var.forAllTermMode fl)) <$> trMatchFlag envO m <*> pure kO <*> trTyBridge (BVar tv : envC) (BVar tv : envO) (shiftEqs eqs) body
                R.ExistsTy flag tv body -> do
                    kC <- trKind envC (tyVarKind tv)
                    kO <- trKind envO (tyVarKind tv)
                    unless (kC == kO) $ failM "varying existential kind in wrapper type bridge"
                    cBod <- trTyBridge (BVar tv : envC) (BVar tv : envO) (shiftEqs eqs) body
                    pure (CoExists (trExistsFlag flag) (CoAll ModeP unmatchableTy kO cBod))
                R.TyConApp tc args -> do
                    mf <- sourceFun envO tc
                    case mf of
                        Just _ -> bridgeTerm envC envO eqs t
                        Nothing
                            | isJust (lookupUpSlotTc envO tc) -> bridgeTerm envC envO eqs t
                            | isJust (lambdaFamily tc) -> bridgeTerm envC envO eqs t
                            | Fam.promotedResultFamily tc args -> do
                                (use, _, _) <- trPromotedFamilyUse tc args
                                trTyBridge envC envO eqs (Fam.useRhs use)
                            | Fam.appliedPromotedResultFamily tc args -> do
                                use <- trAppliedPromotedFamilyUse tc args
                                trTyBridge envC envO eqs (Fam.useRhs use)
                            | isTypeFamilyTyCon tc -> do
                                let mask = maskOf tc args
                                checkFamilyClassifierMask tc args mask
                                (f, declSlots) <- tyConInfoMasked tc mask
                                slotCos <- mapM (slotBridgeCo envC envO) declSlots
                                CoFamilyCong (nat f) . (slotCos ++) <$> mapM (trTyBridge envC envO eqs) (unmasked mask args)
                        Nothing -> case isPromotedDataCon_maybe tc of
                            Just dc | isVanillaDataCon dc && not (retainedTele dc) -> do
                                let dtc = dataConTyCon dc
                                    ntvs = length (tyConTyVars dtc)
                                    (paramArgs, fieldArgs) = splitAt ntvs args
                                    mask = maskOf dtc paramArgs
                                (d, declSlots) <- tyConInfoMasked dtc mask
                                slots <- trSlotsMasked declSlots mask dc
                                if any isPrimSlot slots
                                    then bridgeTerm envC envO eqs t
                                    else do
                                        slotTsC <- mapM (slotArgIn envC) declSlots
                                        slotTsO <- mapM (slotArgIn envO) declSlots
                                        tsC <- (slotTsC ++) <$> mapM (trTy envC) (unmasked mask paramArgs)
                                        tsO <- (slotTsO ++) <$> mapM (trTy envO) (unmasked mask paramArgs)
                                        if tsC == tsO
                                            then CoPro (nat d) (nat (dataConTag dc - 1)) tsO <$> mapM (trTyBridge envC envO eqs) fieldArgs
                                            else bridgeTerm envC envO eqs t
                            Just _ -> bridgeTerm envC envO eqs t
                            Nothing -> do
                                let mask = maskOf tc args
                                (d, declSlots) <- tyConInfoMasked tc mask
                                slotCos <- mapM (slotBridgeCo envC envO) declSlots
                                CoCon (nat d) . (slotCos ++) <$> mapM (trTyBridge envC envO eqs) (unmasked mask args)
                R.AppTy f a
                    | not (isTermApp f) && isTypeRetGhcKind (typeKind f) ->
                        CoApp <$> trTyBridge envC envO eqs f <*> trTyBridge envC envO eqs a
                _ -> bridgeTerm envC envO eqs t
  where
    shiftEqs = map (\(ix, r, vb) -> (ix + 1, r, vb))

    recipeValTy (EqSingleRec _ ty _ _ _ _ _ _ _) = ty
    recipeValTy (EqGroup _ _ d _ _ _ _ _ _ _) = TCon (nat d)
    recipeValTy (EqGroupMember _ ty _ _ _ _ _) = ty

    recipeClosed (EqSingleRec _ _ cl _ _ _ _ _ _) = cl
    recipeClosed (EqGroup _ _ _ cl _ _ _ _ _ _) = cl
    recipeClosed (EqGroupMember _ _ _ _ _ _ cl) = cl

    bridgeTerm cEnv oEnv activeEqs termTy = do
        leftE <- tyExpr cEnv termTy
        rightE <- tyExpr oEnv termTy
        if leftE == rightE
            then pure (CoRefl (reflect rightE))
            else do
                let used = reverse (filter (\(eqIdx, _, _) -> not (freshFlagEs (nat (eqIdx + 1)) [rightE])) activeEqs)
                when (null used) $ failM "wrapper bridge term differs without shared variables"
                let lamEnv = reverse [vb | (_, _, vb) <- used] ++ cEnv
                    argTys = [recipeValTy r | (_, r, _) <- used]
                    closedArgs = [recipeClosed r | (_, r, _) <- used]
                    varArgs = [EVar (nat (eqIdx + 1)) | (eqIdx, _, _) <- used]
                eLamBody <- tyExpr lamEnv termTy
                let lam = foldr (ELamR ModeP Specified TMultMany) eLamBody argTys
                sig <- currentSig
                (cBetaL, redL) <- maybe (failM "wrapper bridge left beta failed") pure (betaChain sig (foldl EApp lam closedArgs) (length used))
                (cBetaR, redR) <- maybe (failM "wrapper bridge right beta failed") pure (betaChain sig (foldl EApp lam varArgs) (length used))
                unless (redL == leftE && redR == rightE) $
                    failM "wrapper bridge reduct mismatch"
                cs <- mapM (\(eqIdx, r, _) -> CoSym <$> sharedToClosedCo oEnv eqIdx r) used
                pure (chainTrans [CoSym cBetaL, CoCall lam cs, cBetaR])

-- | Replace free variable @oldIdx@ with @newIdx@ (where @newIdx < oldIdx@) without shifting other binders.
replaceVarE :: Int -> Int -> Expr -> Expr
replaceVarE oldIdx newIdx expr =
    substE (nat oldIdx) (termRepl (EVar (nat newIdx))) (shiftByE 1 (oldIdx + 1) expr)

{- | Rewrite in-scope 'EqGroupMember' variables (@v_f@) and transparent alias
variables in a kernel type to their group tuple projections or canonical
transparent targets, returning the nominal coercion @ty ~ ty'@ using only
the flat 'CoVar' equalities already in scope (no 'CoStep's on closed group
definitions). See Note [Transparent alias unfolding].
-}
replaceGroupMembersCo :: Sig -> [Bnd] -> Ty -> Maybe (Co, Ty)
replaceGroupMembersCo sig env ty0
    | null eqMembers = Just (CoRefl ty0, ty0)
    | otherwise = go 0 ty0
  where
    dEnv = length env
    eqMembers = collect 0 env
    -- Each member: (valIdx, coAt depth, fTyAt depth, targetExprAt depth).
    collect _ [] = []
    collect eqIdx (BSharedEq (EqGroupMember _ fTy _ gLvl tys j _) : BVar _ : rest) =
        ( eqIdx + 1
        , \depth -> CoVar (nat (eqIdx + depth))
        , const fTy
        , \depth -> projectGroup (EVar (nat (dEnv - 1 - gLvl + depth))) tys j
        )
            : collect (eqIdx + 2) rest
    collect eqIdx (BTransparent (Just nm) fTy body : BVar tv : rest)
        | isGroupMember (eqIdx + 2) body =
            ( eqIdx + 1
            , \depth -> CoVar (nat (eqIdx + depth))
            , (`shiftTyN` shiftTyN (eqIdx + 2) fTy)
            , (`shiftEN` shiftEN (eqIdx + 2) body)
            )
                : collect (eqIdx + 2) rest
        | idName tv == nm
        , EVar ti <- body
        , Just (eqIdxs, targetExpr) <- resolveAliasTarget (Set.singleton (eqIdx + 1)) [eqIdx] (natToInt ti + eqIdx + 2) =
            ( eqIdx + 1
            , \depth -> chainTrans [CoVar (nat (k + depth)) | k <- eqIdxs]
            , (`shiftTyN` shiftTyN (eqIdx + 2) fTy)
            , (`shiftEN` targetExpr)
            )
                : collect (eqIdx + 2) rest
    collect idx (_ : rest) = collect (idx + 1) rest
    -- Follow a chain of named transparent aliases to a transparent group
    -- projection or to the root named transparent variable. Fails closed if
    -- any step targets a non-transparent row or forms a cycle.
    resolveAliasTarget seen eqIdxs targetVal
        | targetVal < 1 || targetVal `Set.member` seen = Nothing
        | BTransparent (Just nm) _ targetBody0 : BVar tv : _ <- drop (targetVal - 1) env
        , idName tv == nm =
            let targetBody = shiftEN (targetVal + 1) targetBody0
             in case targetBody of
                    _
                        | isGroupMember (targetVal + 1) targetBody0 ->
                            Just (eqIdxs ++ [targetVal - 1], targetBody)
                    EVar nextTi ->
                        resolveAliasTarget (Set.insert targetVal seen) (eqIdxs ++ [targetVal - 1]) (natToInt nextTi)
                    _ -> Just (eqIdxs, EVar (nat targetVal))
        | otherwise = Nothing
    -- The body of a member of a transparent group projects a group row. The
    -- body is in the scope @k@ entries below the environment. See Note
    -- [Transparent groups].
    isGroupMember k body = case body of
        ECase _ (EVar gi) _ [_]
            | BTransparent Nothing _ _ : _ <- drop (natToInt gi + k - 1) env -> True
        _ -> False

    allFreshTy depth t = all (\(valIdx, _, _, _) -> freshFlagTy (nat (valIdx + depth)) t) eqMembers
    allFreshK depth k = all (\(valIdx, _, _, _) -> freshFlagK (nat (valIdx + depth)) k) eqMembers

    go depth t
        | allFreshTy depth t = Just (CoRefl t, t)
        | otherwise = case t of
            TVar x ->
                case find (\(valIdx, _, _, _) -> valIdx + depth == natToInt x) eqMembers of
                    Just (_, coAt, _, projAt) -> Just (coAt depth, reflect (projAt depth))
                    Nothing -> Just (CoRefl t, t)
            TArr tm m mp a b -> do
                guard (allFreshTy depth m)
                (cmp, mp') <- go depth mp
                (ca, a') <- go depth a
                (cb, b') <- go depth b
                pure (CoArr tm m cmp ca cb, TArr tm m mp' a' b')
            TAll tm m k b -> do
                guard (allFreshTy depth m && allFreshK depth k)
                (cb, b') <- go (depth + 1) b
                pure (CoAll tm m k cb, TAll tm m k b')
            TExists flag k b -> do
                guard (allFreshK depth k)
                (cb, b') <- go (depth + 1) b
                pure (CoExists flag (CoAll ModeP unmatchableTy k cb), TExists flag k b')
            TPi tm vis mp a b -> do
                (cmp, mp') <- go depth mp
                (ca, a') <- go depth a
                (cb, b') <- go (depth + 1) b
                let c = if mp' == mp && a' == a then CoPi tm vis vis mp a cb else CoPiD tm vis vis cmp ca cb
                pure (c, TPi tm vis mp' a' b')
            TMultMul p q -> do
                (cp, p') <- go depth p
                (cq, q') <- go depth q
                pure (CoMultMul cp cq, TMultMul p' q')
            TApp f a -> case tConSpine t of
                IsConSpine d ts -> do
                    res <- mapM (go depth) ts
                    pure (CoCon d (map fst res), tConApp d (map snd res))
                _ -> do
                    (cf, f') <- go depth f
                    (ca, a') <- go depth a
                    pure (CoApp cf ca, TApp f' a')
            TFam f args -> do
                res <- mapM (go depth) args
                pure (CoFamilyCong f (map fst res), TFam f (map snd res))
            TPro d i ts fs -> do
                guard (all (allFreshTy depth) ts)
                res <- mapM (go depth) fs
                pure (CoPro d i ts (map fst res), TPro d i ts (map snd res))
            TTm e -> do
                let used =
                        [ (valIdx + depth, coAt depth, fTyAt depth, projAt depth)
                        | (valIdx, coAt, fTyAt, projAt) <- eqMembers
                        , not (freshFlagE (nat (valIdx + depth)) e)
                        ]
                if null used
                    then Just (CoRefl t, t)
                    else do
                        let m = length used
                            eAbs = foldl (\acc (r, (vIdx, _, _, _)) -> replaceVarE (vIdx + m) (m - 1 - r) acc) (shiftEN m e) (zip [0 ..] used)
                            lam = foldr (\(r, (_, _, fTy, _)) acc -> ELamR ModeP Specified TMultMany (shiftTyN r fTy) acc) eAbs (zip [0 ..] used)
                            lhsCall = foldl EApp lam [EVar (nat vIdx) | (vIdx, _, _, _) <- used]
                            rhsCall = foldl EApp lam [proj | (_, _, _, proj) <- used]
                        (cL, redL) <- betaChain sig lhsCall m
                        guard (redL == e)
                        (cR, redR) <- betaChain sig rhsCall m
                        let c = chainTrans [CoSym cL, CoCall lam [co | (_, co, _, _) <- used], cR]
                        pure (c, reflect redR)
            _ -> Nothing

-- | Join two types via reduction, falling back to rewriting 'EqGroupMember' variables to group projections.
joinWithGroupMembers :: Sig -> [Bnd] -> (Sig -> Ty -> Ty -> Maybe Co) -> Ty -> Ty -> Maybe Co
joinWithGroupMembers sig env joinFn t1 t2 =
    case joinFn sig t1 t2 of
        Just c -> Just c
        Nothing -> do
            (c1, t1') <- replaceGroupMembersCo sig env t1
            (c2, t2') <- replaceGroupMembersCo sig env t2
            guard (t1' /= t1 || t2' /= t2)
            cJoin <- joinFn sig t1' t2'
            let withLeft = if t1' == t1 then cJoin else CoTrans c1 cJoin
                withRight = if t2' == t2 then withLeft else CoTrans withLeft (CoSym c2)
            pure withRight

{- | The unfolding of a member of a transparent group. The body of the member
equation is @proj_j g@, in the scope of the environment. The result is the
chain from @proj_j g@ to field @j@ of the group body, in which each recursive
call goes through @g@ again. Stepping the projection takes exactly
@1 + length fields@ deterministic kernel steps (one case step plus one beta
step per field). See Note [Transparent groups].
-}
unfoldGroupMember :: Sig -> [Bnd] -> Expr -> Maybe (Co, Expr)
unfoldGroupMember sig env body = case body of
    ECase q gVar@(EVar gi) ty alts
        | k <- natToInt gi
        , k >= 1
        , BTransparent Nothing _ gBody0 : _ <- drop (k - 1) env
        , gBody@(EFix a bodyLam) <- shiftEN (k + 1) gBody0 -> do
            let cEqG = CoVar (nat (k - 1))
                unrolledFix = substE Zero (termRepl gBody) bodyLam
                unrolledVar = substE Zero (termRepl gVar) bodyLam
                w = ELamR ModeP Specified TMultMany a bodyLam
                -- g ~ the group body, with each recursive call through g.
                cRec =
                    chainTrans
                        [ cEqG
                        , CoStep gBody unrolledFix
                        , CoSym (CoStep (EApp w gBody) unrolledFix)
                        , CoCall w [CoSym cEqG]
                        , CoStep (EApp w gVar) unrolledVar
                        ]
                proj t = ECase q t ty alts
                pw = ELamR ModeP Specified TMultMany a (ECase (shiftTyN 1 q) (EVar Zero) (shiftTyN 1 ty) (map (shiftEN 1) alts))
                cProj = chainTrans [CoSym (CoStep (EApp pw gVar) body), CoCall pw [cRec], CoStep (EApp pw unrolledVar) (proj unrolledVar)]
            fields <- case unrolledVar of
                ECon _ _ _ _ _ _ es -> Just es
                _ -> Nothing
            let stepN :: Int -> Expr -> Maybe (Co, Expr)
                stepN 1 e = do
                    e' <- stepExpr sig e
                    Just (CoStep e e', e')
                stepN n e
                    | n > 1 = do
                        e' <- stepExpr sig e
                        (c, e'') <- stepN (n - 1) e'
                        Just (CoTrans (CoStep e e') c, e'')
                    | otherwise = Nothing
            (cSteps, target) <- stepN (1 + length fields) (proj unrolledVar)
            Just (CoTrans cProj cSteps, target)
    _ -> Nothing

{- Note [Transparent alias unfolding]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
At -O2, GHC top-level CSE can turn one transparent source-table binding into
an alias of another (for example, @plusV = plusW@ when both have the same
body). The row for @plusV@ then binds the equation @plusV ~ plusW@
('BTransparent' with body @EVar k@) instead of the 'EFix' or group projection.

'resolveTransparent' follows a chain of 'EVar' bodies through earlier named
'BTransparent' rows, composing their 'CoVar' equations with 'CoTrans' and
recording visited value indices to stop cycles. Each step checks that the
target has a matching named 'BTransparent' equation slot directly above its
'BVar' value slot. An alias to an opaque, assumed, or unnamed row stops
without unfolding and fails closed.

Once the chain reaches the target body:

  * If the target is @EFix a bodyLam@, the composed coercion
    @cSoFar : fVar ~ EFix a bodyLam@ unrolls the fixed point once and folds
    recursive calls back to @fVar@, matching @D:T:plusV@ equations directly.
  * If the target is a transparent group projection ('unfoldGroupMember'),
    the composed coercion links @fVar@ to the unfolded member field.
  * Otherwise, the composed coercion links @fVar@ to the target body.

'replaceGroupMembersCo' also follows named transparent alias chains to a
group projection or canonical transparent target, so 'joinWithGroupMembers'
joins equations whose sides mix @plusV@ and @plusW@ (or aliased group
members).
-}

{- | Pure unfolding of a transparent row, following any chain of named
transparent aliases. See Note [Transparent alias unfolding].
-}
resolveTransparentPure :: Sig -> [Bnd] -> Ty -> Expr -> Int -> Expr -> Co -> (Ty, Expr, Co)
resolveTransparentPure sig env fTy fVar startVal = go (Set.singleton startVal)
  where
    go seen curBody cSoFar = case curBody of
        EFix a bodyLam ->
            let unrolledFix = substE Zero (termRepl curBody) bodyLam
                unrolledVar = substE Zero (termRepl fVar) bodyLam
                w = ELamR ModeP Specified TMultMany a bodyLam
                cRec =
                    chainTrans
                        [ cSoFar
                        , CoStep curBody unrolledFix
                        , CoSym (CoStep (EApp w curBody) unrolledFix)
                        , CoCall w [CoSym cSoFar]
                        , CoStep (EApp w fVar) unrolledVar
                        ]
             in (fTy, unrolledVar, cRec)
        EVar ti
            | targetVal <- natToInt ti
            , targetVal >= 1
            , not (targetVal `Set.member` seen)
            , BTransparent (Just nm) _ targetBody0 : BVar tv : _ <- drop (targetVal - 1) env
            , idName tv == nm ->
                let targetBody = shiftEN (targetVal + 1) targetBody0
                    cNext = CoTrans cSoFar (CoVar (nat (targetVal - 1)))
                 in go (Set.insert targetVal seen) targetBody cNext
        _
            | Just (cMember, target) <- unfoldGroupMember sig env curBody ->
                (fTy, target, CoTrans cSoFar cMember)
        _ -> (fTy, curBody, cSoFar)

{- | Unfold a transparent row, following any chain of named transparent aliases.
See Note [Transparent alias unfolding].
-}
resolveTransparent :: Sig -> [Bnd] -> Ty -> Expr -> Int -> Expr -> Co -> M (Ty, Expr, Co)
resolveTransparent sig env fTy fVar startVal body cEq =
    pure (resolveTransparentPure sig env fTy fVar startVal body cEq)

-- | One application frame in a kernel expression spine.
data AppFrame
    = AFApp Expr
    | AFTApp Ty
    | AFCoApp Co
    | AFCoAppR RCo

-- | Split an expression into its head and application frames from left to right.
splitAppSpine :: Expr -> (Expr, [AppFrame])
splitAppSpine = go []
  where
    go acc (EApp f a) = go (AFApp a : acc) f
    go acc (ETApp f t) = go (AFTApp t : acc) f
    go acc (ECoApp f c) = go (AFCoApp c : acc) f
    go acc (ECoAppR f rc) = go (AFCoAppR rc : acc) f
    go acc h = (h, acc)

-- | Rebuild an expression from its head and application frames.
rebuildAppSpine :: Expr -> [AppFrame] -> Expr
rebuildAppSpine = foldl step
  where
    step f (AFApp a) = EApp f a
    step f (AFTApp t) = ETApp f t
    step f (AFCoApp c) = ECoApp f c
    step f (AFCoAppR rc) = ECoAppR f rc

-- | Shift every variable in an application frame up by one.
shiftFrameOne :: AppFrame -> AppFrame
shiftFrameOne (AFApp a) = AFApp (shiftE Zero a)
shiftFrameOne (AFTApp t) = AFTApp (shiftTy Zero t)
shiftFrameOne (AFCoApp c) = AFCoApp (shiftCo Zero c)
shiftFrameOne (AFCoAppR rc) = AFCoAppR (shiftRCo Zero rc)

{- | Unfold one call whose head is an in-scope transparent ('BTransparent') or
shared ('BSharedUnfold') variable via the checked three-step beta wrapper.
See Note [Joining axioms across inlined transparent helpers].
-}
unfoldTransparentHead :: Sig -> [Bnd] -> Expr -> Maybe (Co, Expr)
unfoldTransparentHead sig env e = case splitAppSpine e of
    (fVar@(EVar idx), frames@(_ : _)) -> do
        let valIdx = natToInt idx
        (fTy', rhsInEnv, cUnfold) <- lookupHeadEq valIdx fVar
        let wrapBody = rebuildAppSpine (EVar Zero) (map shiftFrameOne frames)
            wrap = ELamR ModeP Specified TMultMany fTy' wrapBody
        guard (stepExpr sig (EApp wrap fVar) == Just e)
        unfoldedExpr <- stepExpr sig (EApp wrap rhsInEnv)
        let cHead =
                chainTrans
                    [ CoSym (CoStep (EApp wrap fVar) e)
                    , CoCall wrap [cUnfold]
                    , CoStep (EApp wrap rhsInEnv) unfoldedExpr
                    ]
        pure (cHead, unfoldedExpr)
    _ -> Nothing
  where
    lookupHeadEq valIdx fVar =
        lookupTrans valIdx fVar <|> lookupShared valIdx
    lookupTrans valIdx fVar
        | valIdx >= 1
        , BTransparent _ fTy0 body0 : _ <- drop (valIdx - 1) env =
            let shiftAmt = valIdx + 1
                fTy = shiftTyN shiftAmt fTy0
                body = shiftEN shiftAmt body0
                cEq = CoVar (nat (valIdx - 1))
             in Just (resolveTransparentPure sig env fTy fVar valIdx body cEq)
        | otherwise = Nothing
    lookupShared valIdx
        | BVar tv : _ <- drop valIdx env =
            findShared 0 (idName tv) env
        | otherwise = Nothing
    findShared _ _ [] = Nothing
    findShared ieq nm (BSharedUnfold k fTy rhs0 : _)
        | k == nm = Just (fTy, shiftEN (ieq + 1) rhs0, CoVar (nat ieq))
    findShared ieq nm (_ : rest) = findShared (ieq + 1) nm rest

{- | Reduce an expression to weak-head normal form up to @n@ steps, returning
the step chain and resulting expression.
-}
whnfCo :: Sig -> Int -> Expr -> (Maybe Co, Expr)
whnfCo sig = go Nothing
  where
    go acc 0 e = (acc, e)
    go acc n e = case stepExpr sig e of
        Nothing -> (acc, e)
        Just e' ->
            let stepC = CoStep e e'
                acc' = Just (maybe stepC (`CoTrans` stepC) acc)
             in go acc' (n - 1) e'

{- Note [Joining axioms across inlined transparent helpers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC can inline a small source-table helper (such as @maybeSucc@, @lookupBin@,
@succBin@, @pNode@, @psNode@, @insertAt@, or @lookupPlainAt@) into a
source-table function @f@ while the checked axiom @D:T:f@ retains the helper
call on its right-hand side. When the helper is in scope as a transparent
('BTransparent') or shared ('BSharedUnfold') row, unfolding only @f@ leaves a
reduced case expression on the left and a stuck @EVar@ helper call on the right.

'joinWithHelpers' runs only when 'joinWithGroupMembers' fails, so existing
checked derivations incur zero extra work. It unfolds transparent or shared
heads on either side through the checked three-step beta wrapper
('unfoldTransparentHead'), reduces weak-head steps ('whnfCo'), and decomposes
matching 'TPro', 'CoCall', and 'ECase' ('CoCase') frames with bounded fuel.
Every emitted step is a standard kernel coercion.
-}

{- | Join two types by unfolding in-scope transparent or shared helpers and
decomposing matching constructor, call, and case frames.
See Note [Joining axioms across inlined transparent helpers].
-}
joinWithHelpers :: Sig -> [Bnd] -> Int -> Ty -> Ty -> Maybe Co
joinWithHelpers sig env = go
  where
    go fuel l r
        | l == r = Just (CoRefl l)
        | Just c <- joinWithGroupMembers sig env joinCall l r = Just c
        | fuel <= 0 = Nothing
        | otherwise = do
            let (cL, l1) = whnfTy l
                (cR, r1) = whnfTy r
            cMid <-
                if l1 == r1
                    then Just (CoRefl l1)
                    else
                        joinWithGroupMembers sig env joinCall l1 r1
                            <|> tryStructural fuel l1 r1
                            <|> tryUnfoldRight fuel l1 r1
                            <|> tryUnfoldLeft fuel l1 r1
            pure (wrapBoth cL cMid cR)
    whnfTy (TTm e) =
        let (mc, e') = whnfCo sig 12 e
         in (mc, reflect e')
    whnfTy t = (Nothing, t)
    wrapBoth mcL cMid mcR =
        let withL = case mcL of
                Nothing -> cMid
                Just cL -> if isRefl cMid then cL else CoTrans cL cMid
         in case mcR of
                Nothing -> withL
                Just cR -> if isRefl withL then CoSym cR else CoTrans withL (CoSym cR)
    isRefl CoRefl{} = True
    isRefl _ = False
    tryUnfoldRight fuel l1 (TTm re) = do
        (cRU, re') <- unfoldTransparentHead sig env re
        cMid <- go (fuel - 1) l1 (reflect re')
        pure (if isRefl cMid then CoSym cRU else CoTrans cMid (CoSym cRU))
    tryUnfoldRight _ _ _ = Nothing
    tryUnfoldLeft fuel (TTm le) r1 = do
        (cLU, le') <- unfoldTransparentHead sig env le
        cMid <- go (fuel - 1) (reflect le') r1
        pure (if isRefl cMid then cLU else CoTrans cLU cMid)
    tryUnfoldLeft _ _ _ = Nothing
    tryStructural fuel (TPro d1 i1 ts1 fs1) (TPro d2 i2 ts2 fs2)
        | d1 == d2 && i1 == i2 && ts1 == ts2 && length fs1 == length fs2 =
            CoPro d1 i1 ts1 <$> zipWithM (go (fuel - 1)) fs1 fs2
    tryStructural fuel (TTm le) (TTm re)
        | (h1, xs@(_ : _)) <- splitCallArgs le
        , (h2, ys) <- splitCallArgs re
        , h1 == h2 && length xs == length ys =
            CoCall h1 <$> zipWithM (\x y -> go (fuel - 1) (canonArg x) (canonArg y)) xs ys
    tryStructural fuel (TTm (ECase q1 s1 res1 alts1)) (TTm (ECase q2 s2 res2 alts2))
        | q1 == q2 && res1 == res2 && length alts1 == length alts2 = do
            let s1t = canonArg s1
                s2t = canonArg s2
                a1ts = map canonArg alts1
                a2ts = map canonArg alts2
            guard
                ( unreflect s1t == s1
                    && unreflect s2t == s2
                    && zipWith (\t e -> unreflect t == e) a1ts alts1 == replicate (length alts1) True
                    && zipWith (\t e -> unreflect t == e) a2ts alts2 == replicate (length alts2) True
                )
            cs <- go (fuel - 1) s1t s2t
            calts <- zipWithM (go (fuel - 1)) a1ts a2ts
            pure (CoCase q1 (CoRefl res1) cs calts)
    tryStructural _ _ _ = Nothing
    canonArg e@ETy{} = TTm e
    canonArg e@ECon{} = let t = reflect e in if unreflect t == e then t else TTm e
    canonArg e = reflect e

-- | Unfold a source-table equation using a pre-proved 'BSharedApplied', 'BSharedUnfold', or 'BTransparent' equality binder in scope.
unfoldSharedAxiom :: [Bnd] -> R.Type -> R.Type -> M (Maybe Co)
unfoldSharedAxiom env (R.TyConApp tc args) r = inTypeContext $ do
    mf <- sourceFun env tc
    case mf of
        Nothing
            | Just (valIdx, upTy) <- lookupUpSlotTc env tc
            , valIdx > 0
            , BTransparent Nothing fTy0 body0 <- env !! (valIdx - 1) -> do
                sig <- currentSig
                right <- trTy env r
                let ieq = valIdx - 1
                    shiftAmt = ieq + 2
                    fTy = shiftTyN shiftAmt fTy0
                    body = shiftEN shiftAmt body0
                    cEq = CoVar (nat ieq)
                    fVar = EVar (nat valIdx)
                (fTy', rhsInEnv, cUnfold) <- resolveTransparent sig env fTy fVar valIdx body cEq
                lhsExpr <- applyCallArgsKernelTy env upTy fVar args
                wrapBody <- applyCallArgsKernelTy (BAnon : env) (shiftTy Zero upTy) (EVar Zero) args
                let wrap = ELamR ModeP Specified TMultMany fTy' wrapBody
                unfoldedExpr <- maybe (failM "shared unfold beta step failed") pure (stepExpr sig (EApp wrap rhsInEnv))
                case joinWithGroupMembers sig env joinCall (reflect unfoldedExpr) right
                    <|> joinWithHelpers sig env 4 (reflect unfoldedExpr) right of
                    Just cRest -> do
                        let cHead =
                                chainTrans
                                    [ CoSym (CoStep (EApp wrap fVar) lhsExpr)
                                    , CoCall wrap [cUnfold]
                                    , CoStep (EApp wrap rhsInEnv) unfoldedExpr
                                    ]
                        pure (Just (if cRest == CoRefl right then cHead else CoTrans cHead cRest))
                    Nothing -> failM "shared unfold did not join"
        Nothing -> failM "not a source-table function"
        Just f -> do
            sig <- currentSig
            fExpr <- varRef env f
            right <- trTy env r
            appliedRes <- case findSharedApplied (idName f) 0 env of
                Just (iApp, fLvl, argSpecs, finalBodyStored)
                    | EVar fIdx <- fExpr
                    , natToInt fIdx == length env - 1 - fLvl -> do
                        mInstTys <- matchAppliedArgs env (idType f) args argSpecs
                        case mInstTys of
                            Just instTys -> do
                                let m = length instTys
                                    cApplied = CoNth (Succ Zero) (foldl (\acc t -> CoInst acc (CoRefl t)) (CoVar (nat iApp)) instTys)
                                    instBody =
                                        foldl
                                            (\acc (remAfter, t) -> substE (nat remAfter) (typeRepl (shiftTyN remAfter t)) acc)
                                            (shiftByE (iApp + 1) m finalBodyStored)
                                            (zip [m - 1, m - 2 .. 0] instTys)
                                case joinWithGroupMembers sig env joinCall (reflect instBody) right
                                    <|> joinWithHelpers sig env 4 (reflect instBody) right of
                                    Just cRest -> pure (Just (if cRest == CoRefl right then cApplied else CoTrans cApplied cRest))
                                    Nothing -> pure Nothing
                            Nothing -> pure Nothing
                _ -> pure Nothing
            case appliedRes of
                Just co -> pure (Just co)
                Nothing -> do
                    (fTy, rhsInEnv, cUnfold) <- case findSharedUnfold (idName f) 0 env of
                        Just (ieq, fTy, rhs0) -> pure (fTy, shiftEN (ieq + 1) rhs0, CoVar (nat ieq))
                        Nothing -> case findTransparent (idName f) 0 env of
                            Just (ieq, fTy0, body0) ->
                                let shiftAmt = ieq + 2
                                    fTy = shiftTyN shiftAmt fTy0
                                    body = shiftEN shiftAmt body0
                                    cEq = CoVar (nat ieq)
                                    fVar = EVar (nat (ieq + 1))
                                 in resolveTransparent sig env fTy fVar (ieq + 1) body cEq
                            Nothing -> failM "no pre-proved shared unfolding in scope"
                    lhsExpr <- applyCallArgs env (idType f) fExpr args
                    wrapBody <- applyCallArgs (BAnon : env) (idType f) (EVar Zero) args
                    let wrap = ELamR ModeP Specified TMultMany fTy wrapBody
                    unfoldedExpr <- maybe (failM "shared unfold beta step failed") pure (stepExpr sig (EApp wrap rhsInEnv))
                    case joinWithGroupMembers sig env joinCall (reflect unfoldedExpr) right
                        <|> joinWithHelpers sig env 4 (reflect unfoldedExpr) right of
                        Just cRest -> do
                            let cHead =
                                    chainTrans
                                        [ CoSym (CoStep (EApp wrap fExpr) lhsExpr)
                                        , CoCall wrap [cUnfold]
                                        , CoStep (EApp wrap rhsInEnv) unfoldedExpr
                                        ]
                            pure (Just (if cRest == CoRefl right then cHead else CoTrans cHead cRest))
                        Nothing -> failM "shared unfold did not join"
  where
    findSharedApplied _ _ [] = Nothing
    findSharedApplied nm i (BSharedApplied k fLvl specs body : _) | k == nm = Just (i, fLvl, specs, body)
    findSharedApplied nm i (_ : rest) = findSharedApplied nm (i + 1) rest
    findSharedUnfold _ _ [] = Nothing
    findSharedUnfold nm i (BSharedUnfold k ty rhs : _) | k == nm = Just (i, ty, rhs)
    findSharedUnfold nm i (_ : rest) = findSharedUnfold nm (i + 1) rest
    findTransparent _ _ [] = Nothing
    findTransparent nm i (BTransparent (Just k) ty body : _) | k == nm = Just (i, ty, body)
    findTransparent nm i (_ : rest) = findTransparent nm (i + 1) rest
    matchAppliedArgs _ _ [] [] = pure (Just [])
    matchAppliedArgs curEnv fTy (arg : rest) (spec : specs)
        | Just fTy' <- coreView fTy = matchAppliedArgs curEnv fTy' (arg : rest) (spec : specs)
        | R.ForAllTy _ (Bndr tv _) body <- fTy
        , AppTyArg _ <- spec = do
            t' <- trTy curEnv arg
            let body' = TySubst.substTy (TySubst.extendTvSubst TySubst.emptySubst tv arg) body
            fmap (t' :) <$> matchAppliedArgs curEnv body' rest specs
        | R.DepFunTy _ _ body <- fTy
        , AppTmArg _ <- spec = do
            e' <- tyExpr curEnv arg
            let t' = reflect e'
            if unreflect t' == e'
                then fmap (t' :) <$> matchAppliedArgs curEnv body rest specs
                else pure Nothing
        | R.FunTy af _ _ a body <- fTy
        , isKernelArrFlag af a
        , AppTmArg _ <- spec = do
            e' <- tyExpr curEnv arg
            let t' = reflect e'
            if unreflect t' == e'
                then fmap (t' :) <$> matchAppliedArgs curEnv body rest specs
                else pure Nothing
        | otherwise = pure Nothing
    matchAppliedArgs _ _ _ _ = pure Nothing
unfoldSharedAxiom _ _ _ = failM "not a source-table application"

-- | Look up the Core unfolding of an imported identifier from its 'IdInfo' or 'ExtEnv'.
lookupExtUnfolding :: Id -> M (Maybe Core.CoreExpr)
lookupExtUnfolding v = case Core.maybeUnfoldingTemplate (realIdUnfolding v) of
    Just rhs -> pure (Just rhs)
    Nothing -> do
        ext <- M (\s -> Right (stExt s, s))
        pure $ do
            v' <- Map.lookup (idName v) (extIds ext)
            Core.maybeUnfoldingTemplate (realIdUnfolding v')

{- Note [Mutually recursive imported unfoldings]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An interface gives each identifier its own unfolding. The unfoldings of
several functions can call one another. Expanding one identifier at a
time then reaches a cycle. Recover the component from the definitions
in its module and use the same fixed-point tuple as a local recursive
group. Each member must have a closed lifted type. Translate the tuple
in the empty context so every projection can be reused under a binder.
The result tuple has the original member types. A separate record holds the
open methods. Each method takes the result tuple as its first argument.
The fixed point binds the method record once before it builds the result
tuple. This keeps the recursive tuple out of the bodies of the other methods
when a selector reduces. The kernel checks both declarations and all terms.
See Note [Checking recursive source-table equations].
-}

-- | Group interface unfoldings on demand, retaining only mutual recursion.
externalGroups :: ExtEnv -> Map.Map Module (Map.Map Name [(Id, Core.CoreExpr)])
externalGroups ext = LazyMap.map components byModule
  where
    byModule = Map.fromListWith (++) [(m, [v]) | v <- Map.elems (extIds ext), Just m <- [nameModule_maybe (idName v)]]
    components ids =
        Map.fromList
            [ (idName v, pairs)
            | Core.Rec pairs@(_ : _ : _) <- splitRecBinds [(v, rhs) | v <- ids, Just rhs <- [Core.maybeUnfoldingTemplate (realIdUnfolding v)]]
            , (v, _) <- pairs
            ]

{- | Find previously imported recursive tables called by one unfolding. An
intervening ordinary helper can reference a table in the same module.
-}
tableDependencies :: St -> Module -> [Bnd] -> Core.CoreExpr -> [(Int, [(Id, Ty)], Expr)]
tableDependencies st owner env rhs = Map.elems (visit bound Map.empty (exprAllVarNames rhs))
  where
    bound = Set.fromList [idName f | BGroup _ members <- env, (f, _) <- members]
    groups = Map.findWithDefault Map.empty owner (stExternalGroups st)
    visit _ found [] = found
    visit seen found (name : rest)
        | nameModule_maybe name /= Just owner || name `Set.member` seen = visit seen found rest
        | otherwise =
            let seen' = Set.insert name seen
             in case known name of
                    Just dep@(d, _, _) -> visit seen' (Map.insert d dep found) rest
                    Nothing -> case Map.lookup name (extIds (stExt st)) >>= Core.maybeUnfoldingTemplate . realIdUnfolding of
                        Just body -> visit seen' found (exprAllVarNames body ++ rest)
                        Nothing -> visit seen' found rest
    known name = do
        ECase _ table@(EFix (TCon index) _) _ _ <- Map.lookup name (stExternalMembers st)
        let d = natToInt index
        MkDecl [] [MkCon slots] <- Map.lookup d (stDecls st)
        tys <- mapM (\case SField _ ty -> Just ty; _ -> Nothing) slots
        pairs <- Map.lookup name groups
        if length pairs == length tys then Just (d, zip (map fst pairs) tys, table) else Nothing

-- | Bind each external dependency once in the imported method.
sharedMethod :: Module -> [Bnd] -> Ty -> (Id, Core.CoreExpr) -> M Expr
sharedMethod owner env declared (method, rhs) = do
    deps <- M (\st -> Right (tableDependencies st owner env rhs, st))
    bindTables deps env declared (method, rhs)

-- | Share closed local tables at value occurrences in a recursive method.
sharedLocalMethod :: [Bnd] -> Ty -> (Id, Core.CoreExpr) -> M Expr
sharedLocalMethod env ty method@(_, rhs) = bindTables (Map.elems deps) env ty method
  where
    names = Set.fromList (exprAllVarNames rhs)
    deps = Map.fromList [(d, (d, members, table)) | BDefGroup f d members _ _ (Just table) <- env, idName f `Set.member` names]

-- | Substitute a table binder only when its method keeps its declared type.
bindTables :: [(Int, [(Id, Ty)], Expr)] -> [Bnd] -> Ty -> (Id, Core.CoreExpr) -> M Expr
bindTables deps env declared (method, rhs) =
    case deps of
        [] -> trExpr env rhs
        _ -> do
            let local = [BGroup d members | (d, members, _) <- deps] ++ env
            shared <- tryM $ do
                localTy <- trTy local (idType method)
                unless (localTy == declared) $ failM "a shared recursive table occurs in the method type"
                trExpr local rhs
            case shared of
                Left _ -> trExpr env rhs
                Right e -> pure (foldl (\body (d, _, val) -> ELet TMultMany (TCon (nat d)) val body) e deps)

-- | Inline the closed recursive component containing an imported identifier.
inlineExternalGroup :: Id -> [(Id, Core.CoreExpr)] -> M Expr
inlineExternalGroup root pairs = do
    let ids = map fst pairs
    -- A polymorphic source-table call can require a distinct instantiation
    -- in its type and its body. The tuple translation covers monomorphic groups.
    unless (all (null . fst . splitForAllTyCoVars . idType) ids) $
        failM "polymorphic imported recursive group"
    unless (all (isLiftedTypeKind . typeKind . idType) ids) $ failM "unlifted field in an imported recursive group"
    tys <- mapM (trTy [] . idType) ids
    unless (all (\t -> isJust (I.elaborateTy Zero Zero t)) tys) $ failM "open type in an imported recursive group"
    curMod <- M (\s -> Right (stModuleName s, s))
    let extMod = nameModOf curMod (idName root)
        occKey = intercalate "+" (sort (map getOccString ids))
    d <- allocSynthDecl ("ext-tuple:" ++ extMod ++ ":" ++ occKey) (MkDecl [] [MkCon (map (SField TMultMany) tys)])
    let members = zip ids tys
    rhss <- case nameModule_maybe (idName root) of
        Nothing -> mapM (trExpr [BGroup d members] . snd) pairs
        Just owner -> zipWithM (sharedMethod owner [BGroup d members]) tys pairs
    let record = TCon (nat d)
        methods = map (TArr ModeP unmatchableTy TMultMany record) tys
        tags = map (const TagTm) tys
    m <- allocSynthDecl ("ext-methods:" ++ extMod ++ ":" ++ occKey) (MkDecl [] [MkCon (map (SField TMultMany) methods)])
    let methodTable = ECon (nat m) 0 [] tags [] [] (map (ELam ModeP TMultMany record) rhss)
        applyMethod j = EApp (projectGroup (EVar Zero) methods j) (EVar (Succ Zero))
        fields = ECon (nat d) 0 [] tags [] [] (map applyMethod [0 .. length tys - 1])
        tuple = EFix record (ELet TMultMany (TCon (nat m)) methodTable fields)
        projections = Map.fromList [(idName v, projectGroup tuple tys j) | (j, v) <- zip [0 ..] ids]
    M (\st -> Right ((), st{stExternalMembers = Map.union projections (stExternalMembers st)}))
    maybe (failM "missing imported group projection") pure (Map.lookup (idName root) projections)

-- | Expand an imported identifier, recovering mutual recursion when needed.
inlineExt :: [Bnd] -> Id -> M Expr
inlineExt env v = do
    inTy <- M (\s -> Right (stInType s, s))
    when inTy $ do
        bad <- reachesWithheld v
        when bad $ failM ("withheld or uninterpreted function in a type: " ++ pp v)
    cachedShared <- M (\s -> Right (Map.lookup (idName v) (stSharedDefs s), s))
    case cachedShared of
        Just sd -> instantiateShared env sd
        Nothing -> do
            cachedProof <- M (\s -> Right (Map.lookup (idName v) (stExtProofGroups s), s))
            case cachedProof of
                Just epg -> extProofProjection epg v
                Nothing -> do
                    cached <- M (\s -> Right (Map.lookup (idName v) (stExternalMembers s), s))
                    case cached of
                        Just e -> pure e
                        Nothing -> do
                            shared <- tryM (ensureSharedExt v)
                            case shared of
                                Right (Just sd) -> instantiateShared env sd
                                _ -> do
                                    proofRes <- tryM (ensureExtProofGroup v)
                                    case proofRes of
                                        Right (Just epg) -> extProofProjection epg v
                                        _ -> do
                                            failedProof <- M (\s -> Right (idName v `Set.member` stExtProofFailed s, s))
                                            when failedProof $
                                                failM ("imported proof group outside the subset: " ++ pp v)
                                            result <- tryM (inlineSingle env v)
                                            case result of
                                                Right e -> pure e
                                                Left err
                                                    | any (`isPrefixOf` err) ["cyclic imported unfolding:", "imported unfolding depth limit exceeded:"] -> do
                                                        group <-
                                                            M
                                                                ( \s ->
                                                                    Right
                                                                        ( do
                                                                            modl <- nameModule_maybe (idName v)
                                                                            pairs <- Map.lookup modl (stExternalGroups s) >>= Map.lookup (idName v)
                                                                            if any ((`elem` stSeen s) . idName . fst) pairs then Nothing else Just pairs
                                                                        , s
                                                                        )
                                                                )
                                                        maybe (failM err) (inlineExternalGroup v) group
                                                    | otherwise -> failM err

-- | Expand a single imported unfolding, using a fixed point for self-reference.
inlineSingle :: [Bnd] -> Id -> M Expr
inlineSingle env v = do
    seen <- M (\s -> Right (stSeen s, s))
    when (length seen >= 8) $ failM ("imported unfolding depth limit exceeded: " ++ pp v)
    mrhs <- lookupExtUnfolding v
    case mrhs of
        Nothing -> failM ("free or imported variable: " ++ pp v)
        Just rhs -> withSeen (idName v) $ do
            _ <- trTy env (idType v)
            let isRec =
                    idName v `elem` exprAllVarNames rhs
                        || case sourceTableId_maybe v of
                            Just tc -> tc `elem` exprTyCons rhs
                            Nothing -> False
            if isRec
                then do
                    a <- trTy env (idType v)
                    EFix a <$> trBinderRhs (BVar v : env) v rhs
                else trBinderRhs env v rhs

-- | Whether a type constructor is GHC's wired-in boxed equality @(~)@.
isBoxedEqTyCon :: TyCon -> Bool
isBoxedEqTyCon tc = tc == eqTyCon

{- | Whether a GHC kind ends in @Type@ (a type-constructor kind, as opposed to
a value-level function type @a -> b@ used as a dependent term kind 'KTy').
-}
isTypeRetGhcKind :: R.Type -> Bool
isTypeRetGhcKind k
    | Just k' <- coreView k = isTypeRetGhcKind k'
    | isLiftedTypeKind k = True
    | R.FunTy R.FTF_T_T _ _ _ k2 <- k = isTypeRetGhcKind k2
    | R.FunTy R.FTF_C_T _ _ cty k2 <- k
    , Just (l, r) <- eqSides cty
    , typeKind l `eqType` typeKind r =
        isTypeRetGhcKind k2
    | R.ForAllTy _ (Bndr v _) k2 <- k
    , not (isCoVar v) =
        isTypeRetGhcKind k2
    | R.ForAllTy _ (Bndr v _) k2 <- k
    , isCoVar v
    , Just (l, r) <- eqSides (varType v)
    , typeKind l `eqType` typeKind r =
        isTypeRetGhcKind k2
    | R.DepFunTy _ _ k2 <- k = isTypeRetGhcKind k2
    | otherwise = False

{- Note [Closed family kind classifiers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An ordinary open family can receive a closed datatype as a kind argument.
Specialize that column if a later parameter has exactly that variable as
its native kind. Ordinary type parameters such as a in F a do not qualify.

Use the existing named kind in the declaration key. A datatype classifier
such as Nat decodes to KTy (TCon nat). Type decodes to KType. Constraint
cannot take the Type path. Abstract classifiers and arbitrary type-family
results give no evidence for the new specialization.

The type, axiom and congruence paths use the same mask. Before accepting a
new datatype mask, check it and all argument kinds against the registered
family telescope. Axiom selection uses the authentic branch index.
The existing branch specialization preserves every equation without a
rigid mismatch. Masked coercion arguments must still be reflexive.
-}

-- | Substitute the eligible closed arguments into a specialized declaration.
maskOf :: TyCon -> [R.Type] -> [Maybe R.Type]
maskOf tc args
    | [a, p] <- args
    , Just _ <- retainedSigmaMask tc a p =
        [Just a, Just p]
    | [tag, carrier, _] <- args
    , fixedRecordColumns tc tag carrier =
        [Just tag, Just carrier, Nothing]
    | otherwise = go TySubst.emptySubst (tyConTyVars tc) args
  where
    go _ [] _ = []
    go s (_ : vs) [] = Nothing : go s vs []
    go s (v : vs) (a : as)
        | kindColumn v vs, isConstraintLikeKind a = Nothing : go s vs as
        | canMask (TySubst.substTy s (tyVarKind v)) v vs a
        , isEmptyVarSet (tyCoVarsOfType a) =
            Just a : go (TySubst.extendTvSubst s v a) vs as
        | otherwise = Nothing : go s vs as
    canMask k v vs a =
        (isLiftedTypeKind k && isTypeRetGhcKind a)
            || (kindColumn v vs && tcIsLiftedTypeKind k && isJust (Fam.monomorphicDatatype a))
    kindColumn v vs = case famTyConFlav_maybe tc of
        Just OpenTypeFamilyTyCon -> any (eqType (R.TyVarTy v) . tyVarKind) vs
        _ -> False

-- | Recognize the supported closed and dependent witness telescopes.
retainedSigmaMask :: TyCon -> R.Type -> R.Type -> Maybe (TyCon, [R.Type])
retainedSigmaMask sigma a p = do
    guard (Fam.retainedSigmaHead sigma)
    (tc, args) <- splitTyConApp_maybe (coreFullView p)
    guard (Fam.scopedSumHead tc && length (tyConTyVars tc) == length args + 1)
    case reverse (tyConTyVars tc) of
        w : reversedPrefix | length reversedPrefix `elem` [4, 5] -> do
            let prefix = reverse reversedPrefix
                subst = TySubst.zipTvSubst prefix args
            either (const Nothing) pure (Fam.checkArgumentKinds prefix args)
            guard (eqType a (TySubst.substTy subst (tyVarKind w)))
        _ -> guard (isJust (Fam.monomorphicDatatype a) && all captureType args)
    pure (tc, args)
  where
    captureType (R.TyVarTy v)
        | tcIsLiftedTypeKind (tyVarKind v) = True
        | otherwise = isJust (Fam.monomorphicDatatype (tyVarKind v))
    captureType (R.TermVarTy v) = isJust (Fam.monomorphicDatatype (idType v))
    captureType t =
        isJust (Fam.monomorphicDatatype t)
            || (isJust (Fam.monomorphicDatatype (typeKind t)) && isJust (capturedSumConstructor (typeKind t) t))

-- | Check the exact promoted constructor and witness of a captured carrier.
capturedSumConstructor :: R.Type -> R.Type -> Maybe R.Type
capturedSumConstructor carrier t = do
    (parent, params) <- splitTyConApp_maybe (coreFullView carrier)
    guard (isAlgTyCon parent && not (isNewTyCon parent || isClassTyCon parent || isCoinductiveTyCon parent || isTypeDataTyCon parent))
    (tc, args) <- splitTyConApp_maybe (coreFullView t)
    dc <- isPromotedDataCon_maybe tc
    [scaled] <- pure (dataConOrigArgTys dc)
    guard (dataConTyCon dc == parent && isVanillaDataCon dc && not (retainedTele dc))
    let univ = dataConUnivTyVars dc
    (actual, [field]) <- pure (splitAt (length univ) args)
    guard (eqTypes params actual && length params == length univ)
    guard (typeKind field `eqType` TySubst.substTy (TySubst.zipTvSubst univ actual) (R.scaledThing scaled))
    pure field

{- Note [Fixed carrier records]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A field may use an ordinary open family that returns an index of the
record's carrier. For a saturated record at a closed tag and carrier,
substitute both into its field before checking the family equation.
Keep the relation parameter at its instantiated kind in the telescope.
The mask key keeps the original parameter positions and both nominal
declaration identities. It never gives a kind to an unreduced index.
-}

-- | Recognize the closed tag and carrier of a single-constructor record.
fixedRecordColumns :: TyCon -> R.Type -> R.Type -> Bool
fixedRecordColumns tc tag carrier
    | isJust (Fam.monomorphicDatatype tag)
    , isJust (Fam.monomorphicDatatype carrier)
    , isAlgTyCon tc
    , not (isClassTyCon tc || isNewTyCon tc || isCoinductiveTyCon tc || isTypeDataTyCon tc)
    , tyConRoles tc == [R.Nominal, R.Nominal, R.Representational]
    , [tagVar, carrierVar, relation] <- tyConTyVars tc
    , tcIsLiftedTypeKind (tyVarKind tagVar)
    , tcIsLiftedTypeKind (tyVarKind carrierVar)
    , relationKind carrierVar (tyVarKind relation)
    , [dc] <- tyConDataCons tc
    , isVanillaDataCon dc
    , not (retainedTele dc)
    , [tagBinder, carrierBinder, _] <- dataConUnivTyVars dc =
        any (mentionsFamily tagBinder carrierBinder . R.scaledThing) (dataConOrigArgTys dc)
    | otherwise = False
  where
    relationKind a k = case coreFullView k of
        R.FunTy R.FTF_T_T _ _ x (R.FunTy R.FTF_T_T _ _ y result) ->
            eqType x (R.TyVarTy a) && eqType y (R.TyVarTy a) && tcIsLiftedTypeKind result
        _ -> False

    mentionsFamily tagBinder carrierBinder = visit
      where
        visit t = case coreFullView t of
            R.TyConApp f args -> hasColumns f args || any visit args
            R.AppTy f arg -> visit f || visit arg
            R.FunTy _ _ _ dom cod -> visit dom || visit cod
            R.ForAllTy _ _ body -> visit body
            _ -> False
        hasColumns f args
            | Fam.promotedResultFamily f args
            , R.TyVarTy result <- coreFullView (tyConResKind f)
            , let columns = zip (tyConTyVars f) args
            , Just actual <- lookup result columns
            , eqType actual (R.TyVarTy carrierBinder) =
                any (isTagColumn result) columns
            | otherwise = False
        isTagColumn result (v, actual) =
            v /= result && tcIsLiftedTypeKind (tyVarKind v) && eqType actual (R.TyVarTy tagBinder)

-- | Identify this record specialization when only the mask is available.
isFixedRecordMask :: TyCon -> [Maybe R.Type] -> Bool
isFixedRecordMask tc [Just tag, Just carrier, Nothing] = fixedRecordColumns tc tag carrier
isFixedRecordMask _ _ = False

-- | A mask can contain an ordinary closed kind or a datatype classifier.
hasDatatypeClassifier :: [Maybe R.Type] -> Bool
hasDatatypeClassifier = any (isJust . Fam.monomorphicDatatype) . catMaybes

-- | Validate an eligible datatype classifier against the canonical family telescope.
checkFamilyClassifierMask :: TyCon -> [R.Type] -> [Maybe R.Type] -> M ()
checkFamilyClassifierMask tc args mask =
    when (hasDatatypeClassifier mask) $ do
        families <- M (\st -> Right (stFamily st, st))
        decl <- either failM pure (Fam.lookupFamily families tc)
        let registered = Fam.familyTyCon decl
        unless
            ( Fam.familyFlavour decl == Fam.OpenFamily
                && eqType (tyConKind registered) (tyConKind tc)
                && maskEq mask (maskOf registered args)
            )
            (failM "closed family classifier disagrees with the registered kind telescope")
        either failM pure (Fam.checkArgumentKinds (tyConTyVars registered) args)

-- | Keep the elements at positions where the mask is 'Nothing'.
unmasked :: [Maybe R.Type] -> [a] -> [a]
unmasked mask xs = [x | (Nothing, x) <- zip mask xs]

-- | Substitution replacing each masked parameter variable with its specialized kind.
maskSubst :: [Maybe R.Type] -> [Var] -> TySubst.Subst
maskSubst mask tvs =
    TySubst.zipTvSubst [v | (Just _, v) <- zip mask tvs] [k | Just k <- mask]

-- | Compare two kind masks up to GHC type equality.
maskEq :: [Maybe R.Type] -> [Maybe R.Type] -> Bool
maskEq [] [] = True
maskEq (Nothing : xs) (Nothing : ys) = maskEq xs ys
maskEq (Just a : xs) (Just b : ys) = eqType a b && maskEq xs ys
maskEq _ _ = False

-- | Compute the kind-instantiation mask of a coercion spine over @tc@ (full or partial).
maskOfCos :: TyCon -> [R.Coercion] -> M [Maybe R.Type]
maskOfCos tc cos = do
    let tvs = tyConTyVars tc
        lhsArgs = [l | c <- take (length tvs) cos, let Pair l _ = coercionKind c]
        rhsArgs = [r | c <- take (length tvs) cos, let Pair _ r = coercionKind c]
        maskL = maskOf tc lhsArgs
        maskR = maskOf tc rhsArgs
    unless (length cos <= length tvs && maskEq maskL maskR) $
        failM ("mismatched Type instantiation in coercion for " ++ pp tc)
    case (lhsArgs, rhsArgs, cos) of
        ([a, p], [b, q], [domainCo, payloadCo])
            | Just (l, ls) <- retainedSigmaMask tc a p
            , Just (r, rs) <- retainedSigmaMask tc b q ->
                unless
                    ( l == r
                        && eqTypes ls rs
                        && isStrictReflNomCo domainCo
                        && isReflCo payloadCo
                        && coercionRole payloadCo `elem` [R.Nominal, R.Representational]
                    )
                    $ failM "retained Sigma parameters require the same codomain and reflexive evidence"
        _ -> pure ()
    let masked = [c | (Just _, c) <- zip maskL cos]
        reflexive
            | isFixedRecordMask tc maskL = isStrictReflNomCo
            | otherwise = isReflCo
    unless (all reflexive masked) $
        failM ("non-reflexive Type argument in coercion for " ++ pp tc)
    pure maskL

{- Note [Form A declarations over slots]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A declaration in the kernel signature ('MkDecl', 'MkNewDecl', 'MkFamilyDecl')
must be closed. It cannot refer to free variables of the module telescope.
When a datatype, newtype, or type family refers to top-level value slots
(transparent local source-table functions or upstream @--dep@ bindings), the
importer abstracts those slots as leading 'KTy' parameters of the declaration
(Form A in PLAN.md).

  1. Slot discovery ('computeDeclSlots'). Start from the parameter kinds and
     constructor, newtype, or family types of the declaration, specialized by
     its kind mask. Collect all transitively reachable top-level value slots
     in 'stTopEnv' (both matched 'BVar' rows and lazy-EPS unmatched 'BUpSlot'
     rows). Stop at already-known declarations in 'stDeclSlots' and at seeded
     zero-slot declarations in 'stDecls'. Pinned functions ('stPinnedDefs',
     'BDef', 'BUpDef') and external non-@--dep@ functions stay inlined instead
     of becoming slots.
  2. Canonical order and ABI stability. Order the discovered slots
     topologically by slot-type dependencies, and break ties by
     @(ModuleName, OccName)@. Reordering two independent upstream functions
     keeps the declaration AST and its ABI hash identical. Because the
     declaration only records the 'KTy' type of each slot (never its body),
     editing a transparent function's body keeps the declaration ABI hash and
     all 'SlotVal'-only downstream clients valid, while invalidating 'SlotEq'
     clients that reduce the function.
  3. Leading parameters and use sites. Prepend the slot 'KTy' kinds before the
     unmasked GHC parameters in 'MkDecl', 'MkNewDecl', and 'MkFamilyDecl'.
     Prepend the in-scope slot arguments at every use site ('TCon', 'TPro',
     'TFam', 'ECon', 'CoCon', 'CoPro', 'CoFamily', 'CoFamilyCong', 'RCoCon',
     'RCoNew', 'trCase', 'trCaseR', class selectors, and 'trTyBridge'). Shift
     nominal 'SelTyCon' indices by the slot count ('selTyConIndex'). For
     'RCoCon', compute the least sound kernel role of each leading slot
     parameter ('inferSigRoles', matching "DHCore.Dep.Roles") so reflexive
     slot arguments use 'RANom', 'RARep', or 'RAPhant' as required.
  4. Fast-path pin for declarations needing reduction (Open Point 2a). A
     constructor or equation can embed a @D:T:f@ axiom cast inside 'R.CastTy'
     or 'R.CoercionTy' (detected by 'typeCoRuleTyCons'). Because 'MkDecl' has
     no coercion parameter ('ECoer') yet, 'pinnedSourceDefs' keeps those
     'declCoRoots' pinned as 'BDef' copies (0 occurrences across all 81
     self-host modules). Removing this fast-path pin requires adding 'ECoer'
     parameters to 'MkDecl' (tracked in PLAN.md).
  5. Upstream @.ohs@ cross-check. When 'tyConInfoMasked' sees a declaration
     seeded from 'ueSig' whose slot list is not yet cached, it compares the
     seeded parameter count with the unmasked GHC parameter count. If extra
     leading parameters exist, it computes and caches the slot list and checks
     that the leading 'slotKs' match 'ueSig' exactly.
-}

{- Note [Form A family slot ordering]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Family pattern captures bind from left to right. The rightmost capture
has de Bruijn index zero, as in 'paramCtx'. Check each capture kind
with the preceding captures in scope.

The leading Form A slots come first in the capture patterns, binder
telescope, and arguments supplied to 'CoFamily'. Extend the RHS scope
with the captures after the slots. A parameter or capture kind can refer
to the slots in that prefix. 'WfFamilyRules' checks the reconstructed LHS
against the declaration telescope. 'CoFamily' checks the actual slot and
capture arguments at the instantiated kinds in the same order.

Check each slot kind with only its preceding slots in scope.
This is the same prefix that 'WfKinds' checks in the declaration.
-}

{- | Collect 'R.AxiomCo' rule type constructors occurring inside 'R.CastTy' or
'R.CoercionTy' nodes of a GHC type. See Note [Form A declarations over slots].
-}
typeCoRuleTyCons :: R.Type -> [TyCon]
typeCoRuleTyCons t
    | Just t' <- coreView t = typeCoRuleTyCons t'
typeCoRuleTyCons t = case t of
    R.CastTy inner co -> typeCoRuleTyCons inner ++ coTyCons False co
    R.CoercionTy co -> coTyCons False co
    R.AppTy f a -> typeCoRuleTyCons f ++ typeCoRuleTyCons a
    R.TyConApp _ ts -> concatMap typeCoRuleTyCons ts
    R.FunTy _ m mult a b -> concatMap typeCoRuleTyCons [m, mult, a, b]
    R.ForAllTy m (Bndr b _) body -> typeCoRuleTyCons m ++ typeCoRuleTyCons (varType b) ++ typeCoRuleTyCons body
    R.DepFunTy _ b body -> typeCoRuleTyCons (idType b) ++ typeCoRuleTyCons body
    R.DepDictTy b body -> typeCoRuleTyCons (idType b) ++ typeCoRuleTyCons body
    R.ExistsTy _ v body -> typeCoRuleTyCons (tyVarKind v) ++ typeCoRuleTyCons body
    R.TermAppTy _ a -> typeCoRuleTyCons a
    R.ClassAppTy _ ts d a k -> concatMap typeCoRuleTyCons (d : a : k : ts)
    R.TyVarTy{} -> []
    R.TermVarTy{} -> []
    R.LitTy{} -> []

-- | Parameter kinds of any kernel declaration.
declParamKinds :: Decl -> [Kind]
declParamKinds (MkDecl ks _) = ks
declParamKinds (MkCoDecl ks _) = ks
declParamKinds (MkNewDecl ks _) = ks
declParamKinds (MkFamilyDecl ks _ _) = ks

-- | Remap free variables of a kernel type from a base environment of length @nBase@ to a new slot environment of length @kNew@.
remapTy :: Int -> Int -> IntMap.IntMap Int -> Ty -> M Ty
remapTy nBase kNew slotMap t0
    | isClosedTy t0 = pure t0
    | otherwise = foldM step (shiftTyN kNew t0) [nBase - 1, nBase - 2 .. 0]
  where
    step acc oldIdx =
        let curIdx = oldIdx + kNew
         in case IntMap.lookup oldIdx slotMap of
                Just newIdx -> pure (substTy (nat curIdx) (termRepl (EVar (nat newIdx))) acc)
                Nothing
                    | freshFlagTy (nat curIdx) acc -> pure (substTy (nat curIdx) (typeRepl unmatchableTy) acc)
                    | otherwise -> failM "upstream slot type mentions a binding outside the declaration slots"

-- | Look up a source-table family @T:f@ against unmatched upstream 'BUpSlot' rows in scope.
lookupUpSlotTc :: [Bnd] -> TyCon -> Maybe (Int, Ty)
lookupUpSlotTc env tc
    | not (isTypeFamilyTyCon tc) = Nothing
    | otherwise = do
        let tcNm = tyConName tc
        occ <- stripPrefix "T:" (getOccString tcNm)
        m <- moduleNameString . moduleName <$> nameModule_maybe tcNm
        go 0 m occ env
  where
    go _ _ _ [] = Nothing
    go i m occ (BUpSlot m' occ' ty : _)
        | m' == m && occ' == occ = Just (i, ty)
    go i m occ (_ : rest) = go (i + 1) m occ rest

-- | Apply type-level call arguments guided by a kernel function type (for unmatched 'BUpSlot' rows).
applyCallArgsKernelTy :: [Bnd] -> Ty -> Expr -> [R.Type] -> M Expr
applyCallArgsKernelTy _ _ acc [] = pure acc
applyCallArgsKernelTy env fTy acc (arg : rest) = case fTy of
    TAll _ _ _ body -> do
        t' <- trTy env arg
        applyCallArgsKernelTy env body (ETApp acc t') rest
    TPi _ _ _ _ body -> do
        e' <- tyExpr env arg
        applyCallArgsKernelTy env body (EApp acc e') rest
    TArr _ _ _ _ body -> do
        e' <- tyExpr env arg
        applyCallArgsKernelTy env body (EApp acc e') rest
    _ -> failM "unexpected kernel type in upstream slot call"

-- | Translate a nominal coercion over an unmatched 'BUpSlot' source-table family into 'CoCall'.
trCallCoKernelTy :: [Bnd] -> R.Coercion -> Expr -> Ty -> [R.Coercion] -> M Co
trCallCoKernelTy env whole = go
  where
    go acc (TAll _ _ _ body) (c : rest) = do
        unless (isReflCo c) $
            failM ("non-reflexive type argument of a function coercion: " ++ pp whole)
        let Pair l _ = coercionKind c
        t' <- trTy env l
        go (ETApp acc t') body rest
    go acc _ rest
        | any isReflTypeArg rest = failM ("a reflexive Type-kinded argument of a function coercion: " ++ pp whole)
        | otherwise = CoCall acc <$> mapM (trCo env) rest

-- | Resolve one Form A declaration slot to its argument type in @env@.
slotArgIn :: [Bnd] -> DeclSlot -> M Ty
slotArgIn env (DeclSlotId v _ _) = case bndOf v env of
    Just (i, BVar _) -> pure (TVar (nat i))
    Just (i, BGroup _ members) -> case elemIndex v (map fst members) of
        Just j -> pure (reflect (groupProj i (map (shiftTyN (i + 1) . snd) members) j))
        Nothing -> failM ("importer bug: missing declaration slot in group: " ++ pp v)
    _ -> failM ("declaration slot not in scope: " ++ pp v)
slotArgIn env (DeclSlotUp m occ _) =
    case findIndex (\case BUpSlot m' occ' _ -> m' == m && occ' == occ; _ -> False) env of
        Just i -> pure (TVar (nat i))
        Nothing -> failM ("upstream declaration slot not in scope: " ++ m ++ "." ++ occ)
slotArgIn env (DeclSlotType _ actual) = trTy env actual

-- | Nominal bridge coercion for a Form A declaration slot across a sharing wrapper.
slotBridgeCo :: [Bnd] -> [Bnd] -> DeclSlot -> M Co
slotBridgeCo envC envO slot = do
    tC <- slotArgIn envC slot
    tO <- slotArgIn envO slot
    if tC == tO
        then pure (CoRefl tO)
        else failM "varying declaration slot in wrapper type bridge"

-- | Pure least sound role inference mirroring "DHCore.Dep.Roles" for Form A 'RCoCon' arguments.
inferSigRoles :: Sig -> [[D.Role]]
inferSigRoles sig = go (map initDecl sig)
  where
    initDecl (MkFamilyDecl ks _ _) = nominalParams ks
    initDecl (MkDecl ks _) = map (const D.RPhant) ks
    initDecl (MkCoDecl ks _) = map (const D.RPhant) ks
    initDecl (MkNewDecl ks _) = map (const D.RPhant) ks

    maxRole D.RPhant r = r
    maxRole D.RRep D.RPhant = D.RRep
    maxRole D.RRep r = r
    maxRole D.RNom _ = D.RNom

    bumpAt _ _ [] = []
    bumpAt 0 req (r : rs) = maxRole r req : rs
    bumpAt p req (r : rs) = r : bumpAt (p - 1) req rs

    bumpVar d x req rs
        | x >= d = bumpAt (x - d) req rs
        | otherwise = rs

    bumpTy _ _ _ D.RPhant rs = rs
    bumpTy rt d t req rs = snd (bumpApp rt d t req rs)

    bumpKind _ _ (KUnboxed _) rs = rs
    bumpKind _ _ KType rs = rs
    bumpKind rt d (KTy a) rs = bumpTy rt d a D.RNom rs
    bumpKind rt d (KFun m k1 k2) rs = bumpTy rt d m D.RNom (bumpKind rt (d + 1) k2 (bumpKind rt d k1 rs))
    bumpKind rt d (KCoFun t1 t2 k2) rs = bumpTy rt d t1 D.RNom (bumpTy rt d t2 D.RNom (bumpKind rt (d + 1) k2 rs))

    bumpTys rt d us req rs = foldl (\acc u -> bumpTy rt d u req acc) rs us

    bumpApp rt d t req rs = case t of
        TVar x -> (Nothing, bumpVar d (natToInt x) req rs)
        TArr _ m mp a b -> (Nothing, bumpTy rt d mp D.RNom (bumpTy rt d m D.RNom (bumpTy rt d b req (bumpTy rt d a req rs))))
        TAll _ m k b -> (Nothing, bumpTy rt d m D.RNom (bumpTy rt (d + 1) b req (bumpKind rt d k rs)))
        TExists _ k b -> (Nothing, bumpTy rt (d + 1) b req (bumpKind rt d k rs))
        TPi _ _ mp a b -> (Nothing, bumpTy rt (d + 1) b req (bumpTy rt d a D.RNom (bumpTy rt d mp D.RNom rs)))
        TCoArr t1 t2 b -> (Nothing, bumpTy rt (d + 1) b req (bumpTy rt d t2 D.RNom (bumpTy rt d t1 D.RNom rs)))
        TCoArrR t1 t2 b -> (Nothing, bumpTy rt (d + 1) b req (bumpTy rt d t2 req (bumpTy rt d t1 req rs)))
        TMatchability -> (Nothing, rs)
        TMultiplicity -> (Nothing, rs)
        TMultOne -> (Nothing, rs)
        TMultMany -> (Nothing, rs)
        TMultMul p q -> (Nothing, bumpTy rt d q D.RNom (bumpTy rt d p D.RNom rs))
        TSize -> (Nothing, rs)
        TExtSize -> (Nothing, rs)
        TSize0 -> (Nothing, rs)
        TSizeUp i -> (Nothing, bumpTy rt d i D.RNom rs)
        TSizeMax i j -> (Nothing, bumpTy rt d j D.RNom (bumpTy rt d i D.RNom rs))
        TSizeFin i -> (Nothing, bumpTy rt d i D.RNom rs)
        TSizeInfty -> (Nothing, rs)
        TSizeLt _ i j -> (Nothing, bumpTy rt d j D.RNom (bumpTy rt d i D.RNom rs))
        TSizeLe _ i j -> (Nothing, bumpTy rt d j D.RNom (bumpTy rt d i D.RNom rs))
        TSizeSub a b -> (Nothing, bumpTy rt d b D.RNom (bumpTy rt d a D.RNom rs))
        TDelayed _ i fn -> (Nothing, bumpTy rt d fn D.RNom (bumpTy rt d i D.RNom rs))
        TSizeArr p b -> (Nothing, bumpTy rt d b req (bumpTy rt d p D.RNom rs))
        TCApp f _ -> (Nothing, bumpTy rt d f req rs)
        TPrim _ -> (Nothing, rs)
        TSolo a -> (Nothing, bumpTy rt d a req rs)
        TCon dc -> (Just (rolesOf rt dc), rs)
        TApp f a -> case bumpApp rt d f req rs of
            (Just (r : drs), rs1) -> (Just drs, bumpTy rt d a (composeRole req r) rs1)
            (Just [], rs1) -> (Just [], bumpTy rt d a (composeRole req D.RNom) rs1)
            (Nothing, rs1) -> (Nothing, bumpTy rt d a (composeRole req D.RNom) rs1)
        TCast inner _ -> (Nothing, bumpTy rt d inner req rs)
        TFam _ args -> (Nothing, bumpTys rt d args D.RNom rs)
        TPro _ _ ts fs -> (Nothing, bumpTys rt d fs D.RNom (bumpTys rt d ts D.RNom rs))
        THidden e -> (Nothing, bumpExpr rt d e rs)
        TTm e -> (Nothing, bumpExpr rt d e rs)

    bumpExprs rt d es rs = foldl (\acc e -> bumpExpr rt d e acc) rs es

    bumpExpr rt d expr rs = case expr of
        EMatch _ -> rs
        EMultOne -> rs
        EMultMany -> rs
        EMultMul e1 e2 -> bumpExpr rt d e2 (bumpExpr rt d e1 rs)
        ESize0 -> rs
        ESizeUp e -> bumpExpr rt d e rs
        ESizeMax e1 e2 -> bumpExpr rt d e2 (bumpExpr rt d e1 rs)
        ESizeFin e -> bumpExpr rt d e rs
        ESizeInfty -> rs
        EVar x -> bumpVar d (natToInt x) D.RNom rs
        ELam _ _ _ b -> bumpExpr rt (d + 1) b rs
        ELamR _ _ _ _ b -> bumpExpr rt (d + 1) b rs
        EApp f a -> bumpExpr rt d a (bumpExpr rt d f rs)
        ETLam _ _ b -> bumpExpr rt (d + 1) b rs
        ETApp e t -> bumpTy rt d t D.RNom (bumpExpr rt d e rs)
        ECoLam _ _ b -> bumpExpr rt (d + 1) b rs
        ECoLamR _ _ b -> bumpExpr rt (d + 1) b rs
        ECoApp f _ -> bumpExpr rt d f rs
        ECoAppR f _ -> bumpExpr rt d f rs
        ECast e _ -> bumpExpr rt d e rs
        ECastR e _ -> bumpExpr rt d e rs
        ESubMult e _ -> bumpExpr rt d e rs
        ESizeOrdLam _ b -> bumpExpr rt (d + 1) b rs
        ESizeSubLam _ _ b -> bumpExpr rt (d + 1) b rs
        ESizeOrdApp f _ -> bumpExpr rt d f rs
        ESizeSubApp f _ -> bumpExpr rt d f rs
        EDelay _ _ _ e -> bumpExpr rt d e rs
        EForce _ _ e -> bumpExpr rt d e rs
        ECoerceSize e _ -> bumpExpr rt d e rs
        EPack _ w e -> bumpExpr rt d e (bumpTy rt d w D.RNom rs)
        EUnpack _ _ p _ b -> bumpExpr rt (d + 2) b (bumpExpr rt d p rs)
        EObservedField _ cur _ -> bumpExpr rt d cur rs
        EPrivateField _ _ cur -> bumpExpr rt d cur rs
        EObservedCase _ p q _ arms -> bumpExprs rt (d + 2) arms (bumpExpr rt d q (bumpExpr rt d p rs))
        EUnpackNested _ p _ arms -> bumpExprs rt (d + 2) arms (bumpExpr rt d p rs)
        EUnpackCase _ p _ arms -> bumpExprs rt (d + 1) arms (bumpExpr rt d p rs)
        EUnpackPack _ _ w e body -> bumpExpr rt (d + 2) body (bumpExpr rt d e (bumpTy rt d w D.RNom rs))
        ECon _ _ _ _ xs _ es -> bumpExprs rt d es (bumpTys rt d xs D.RNom rs)
        ECaseMatch e _ m u -> bumpExpr rt d u (bumpExpr rt d m (bumpExpr rt d e rs))
        EIntAdd _ a b -> bumpExpr rt d b (bumpExpr rt d a rs)
        ESolo e -> bumpExpr rt d e rs
        ECaseSolo p arm -> bumpExpr rt d arm (bumpExpr rt d p rs)
        ECaseLit e _ _ alts def -> bumpExpr rt (d + 1) def (bumpExprs rt (d + 1) alts (bumpExpr rt d e rs))
        ECase _ e _ alts -> bumpExprs rt d alts (bumpExpr rt d e rs)
        ECaseR _ _ e _ _ alts -> bumpExprs rt d alts (bumpExpr rt d e rs)
        ELet _ _ a b -> bumpExpr rt (d + 1) b (bumpExpr rt d a rs)
        EFix _ e -> bumpExpr rt (d + 1) e rs
        ETy t -> bumpTy rt d t D.RNom rs
        ELit _ -> rs
        EAbsurd _ _ -> rs

    bumpKinds _ [] _ rsRev = rsRev
    bumpKinds _ (_ : _) [] rsRev = rsRev
    bumpKinds rt (k : ks) (r : rs) rsRev = bumpKinds rt ks rs (r : bumpKind rt 0 k rsRev)

    bumpSlots _ _ [] rs = rs
    bumpSlots rt d (SEx k : slots) rs = bumpSlots rt (d + 1) slots (bumpKind rt d k rs)
    bumpSlots rt d (SEq (MkEqn l r) : slots) rs = bumpSlots rt (d + 1) slots (bumpTy rt d r D.RNom (bumpTy rt d l D.RNom rs))
    bumpSlots rt d (SEqR (MkEqn l r) : slots) rs = bumpSlots rt d slots (bumpTy rt d r D.RRep (bumpTy rt d l D.RRep rs))
    bumpSlots rt d (SPrimField _ : slots) rs = bumpSlots rt d slots rs
    bumpSlots rt d (SSizeOrd _ _ l r : slots) rs = bumpSlots rt d slots (bumpTy rt d r D.RNom (bumpTy rt d l D.RNom rs))
    bumpSlots rt d (SField mp f : slots) rs = bumpSlots rt (d + 1) slots (bumpTy rt d f D.RRep (bumpTy rt d mp D.RNom rs))

    stepDecl _ (MkFamilyDecl ks _ _) _ = nominalParams ks
    stepDecl rt (MkDecl ks cs) rs = revRoles (foldl (\acc (MkCon ss) -> bumpSlots rt 0 ss acc) (bumpKinds rt ks rs []) cs)
    stepDecl rt (MkCoDecl ks cs) rs = revRoles (foldl (\acc (MkCon ss) -> bumpSlots rt 0 ss acc) (bumpKinds rt ks rs []) cs)
    stepDecl rt (MkNewDecl ks rep) rs = revRoles (bumpTy rt 0 rep D.RRep (bumpKinds rt ks rs []))

    go rt =
        let rt' = zipWith (stepDecl rt) sig rt
         in if rt' == rt then rt else go rt'

-- | Reflexive representational arguments for the leading Form A slot parameters of declaration @d@.
reflSlotRArgs :: [Bnd] -> Int -> [DeclSlot] -> M [RArg]
reflSlotRArgs _ _ [] = pure []
reflSlotRArgs env d slots = do
    sig <- currentSig
    let rt = inferSigRoles sig
        declRoles = if d < length rt then rt !! d else []
        slotRoles = take (length slots) declRoles
    unless (length slotRoles == length slots) $
        failM "declaration role count mismatch for slot parameters"
    ts <- mapM (slotArgIn env) slots
    pure (zipWith mkReflRArg slotRoles ts)
  where
    mkReflRArg D.RNom t = RANom (CoRefl t)
    mkReflRArg D.RRep t = RARep (RCoRefl t)
    mkReflRArg D.RPhant t = RAPhant t t

-- | Classification of an identifier referenced inside a declaration.
data DeclSlotClass
    = DSCNone
    | DSCSlot !DeclSlot
    | DSCInlinedLocal !Id !Core.CoreExpr
    | DSCInlinedUp !Int !Expr

-- | Work item for 'computeDeclSlots'.
data DeclSlotWork
    = DSWType !R.Type
    | DSWDecl !TyCon ![Maybe R.Type]
    | DSWUpTy !Int !Ty
    | DSWUpExpr !Int !Expr

-- | Collect the declaration types of @tc@ specialized by kind mask @mask@.
declTypesFor :: Fam.FamilyEnv -> TyCon -> [Maybe R.Type] -> [R.Type]
declTypesFor families tc mask =
    let tvs = tyConTyVars tc
        kSubst = maskSubst mask tvs
        sub = TySubst.substTy kSubst
        paramKds = map (sub . tyVarKind) (unmasked mask tvs) ++ [sub (tyConResKind tc)]
     in paramKds
            ++ if isTypeFamilyTyCon tc
                then case Fam.lookupFamily families tc of
                    Right decl ->
                        concat
                            [ map sub (coAxBranchRHS br : coAxBranchLHS br ++ map tyVarKind (coAxBranchTyVars br))
                            | (_, (_, br)) <- Fam.specializedBranches mask decl
                            ]
                    Left _ -> map sub (lambdaDeclTypes families tc)
                else
                    if isNewTyCon tc
                        then
                            let allTys = [maybe (R.TyVarTy v) id m | (m, v) <- zip mask tvs]
                             in [newTyConInstRhs tc allTys]
                        else
                            if isAlgTyCon tc
                                then concatMap (conDeclTypes kSubst) (tyConDataCons tc)
                                else []
  where
    conDeclTypes kSubst dc =
        let (_, _, eqSpec, theta, args, _) = dataConFullSig dc
            sub = TySubst.substTy kSubst
            proofTys = maybe (map (sub . eqSpecType) eqSpec) (map sub . snd) (dataConGadtProof_maybe dc)
         in map (sub . varType) (dataConExTyCoVars dc)
                ++ proofTys
                ++ map (sub . varType) (dataConRetainedResultProofs dc)
                ++ map sub theta
                ++ map (sub . R.scaledThing) args
                ++ map (sub . varType . ctb_var) (dataConTeleBndrs dc)

-- | Collect type-constructor applications, free variables, and coercion endpoint types inside a GHC type.
typeSlotRefs :: R.Type -> ([(TyCon, [R.Type])], [Var], [R.Type])
typeSlotRefs = go Set.empty
  where
    go bound t
        | Just t' <- coreView t = go bound t'
    go bound t = case t of
        R.TyConApp tc args ->
            let (tcs, vs, cs) = goMany bound args
             in ((tc, args) : tcs, vs, cs)
        R.AppTy f a -> combine (go bound f) (go bound a)
        R.FunTy _ m mult a b -> goMany bound [m, mult, a, b]
        R.ForAllTy m (Bndr b _) body ->
            combine (goMany bound [m, varType b]) (go (Set.insert (varName b) bound) body)
        R.DepFunTy _ b body ->
            combine (go bound (idType b)) (go (Set.insert (idName b) bound) body)
        R.DepDictTy b body ->
            combine (go bound (idType b)) (go (Set.insert (idName b) bound) body)
        R.ExistsTy _ v body ->
            combine (go bound (tyVarKind v)) (go (Set.insert (varName v) bound) body)
        R.TermAppTy f a ->
            let (tcs, vs, cs) = go bound a
             in (tcs, if idName f `Set.member` bound then vs else f : vs, cs)
        R.TermVarTy v ->
            ([], [v | not (idName v `Set.member` bound)], [])
        R.TyVarTy v ->
            ([], [v | not (varName v `Set.member` bound)], [])
        R.ClassAppTy sel ts d a k ->
            let (tcs, vs, cs) = goMany bound (d : a : k : ts)
             in (tcs, if idName sel `Set.member` bound then vs else sel : vs, cs)
        R.CastTy inner co ->
            let Pair l r = coercionKind co
             in combine (go bound inner) ([], [], [l, r])
        R.CoercionTy co ->
            let Pair l r = coercionKind co
             in ([], [], [l, r])
        R.LitTy{} -> ([], [], [])

    goMany bound = foldr (combine . go bound) ([], [], [])
    combine (t1, v1, c1) (t2, v2, c2) = (t1 ++ t2, v1 ++ v2, c1 ++ c2)

{- | Discover and canonically order the top-level value slots required by declaration @(rootTc, rootMask)@.
See Note [Form A declarations over slots].
-}
computeDeclSlots :: TyCon -> [Maybe R.Type] -> M [DeclSlot]
computeDeclSlots rootTc rootMask = do
    st <- M (\s -> Right (s, s))
    let topEnv = stTopEnv st
        curMod = stModuleName st
        families = stFamily st
        lookupUpIdx m occ = go 0 topEnv
          where
            go _ [] = Nothing
            go i (BUpSlot m' occ' _ : _) | m' == m && occ' == occ = Just i
            go i (_ : rest) = go (i + 1) rest
        resolveSourceTc tc
            | not (isTypeFamilyTyCon tc) = Nothing
            | otherwise =
                let tcNm = tyConName tc
                    stripped = stripPrefix "T:" (getOccString tcNm)
                    exactVar v = isId v && sourceTableId_maybe v == Just tc
                    sameModOcc strippedStr v =
                        isId v
                            && not (isWithheldBodyId v)
                            && isNothing (uninterpTableId_maybe v)
                            && nameModule_maybe (idName v) == nameModule_maybe tcNm
                            && getOccString v == strippedStr
                    collect p = reverse (concatMap (cand p) topEnv)
                    cand p (BVar v) = [v | p v]
                    cand p (BCaseDef v _) = [v | p v]
                    cand p (BDef v _ _) = [v | p v]
                    cand p (BUpDef v _ _) = [v | p v]
                    cand p (BDefGroup v _ _ _ _ _) = [v | p v]
                    cand p (BGroup _ members) = [v | (v, _) <- members, p v]
                    cand _ _ = []
                 in case collect exactVar of
                        v : _ -> Just v
                        [] ->
                            Map.lookup tcNm (stLocalSourceTcs st)
                                <|> Map.lookup tcNm (extSourceTcs (stExt st))
                                <|> case stripped of
                                    Nothing -> Nothing
                                    Just strippedStr ->
                                        listToMaybe (collect (sameModOcc strippedStr))
                                            <|> listToMaybe [v | (v, _, _) <- Map.elems (stLocalDefs st), sameModOcc strippedStr v]
        classifyId v
            | not (isId v) = DSCNone
            | otherwise = case bndOf v topEnv of
                Just (_, BVar w) -> DSCSlot (DeclSlotId w (nameModOf curMod (idName w)) (getOccString w))
                Just (_, BGroup _ _) -> DSCSlot (DeclSlotId v (nameModOf curMod (idName v)) (getOccString v))
                Just (_, BDef w rhs _) -> DSCInlinedLocal w rhs
                Just (_, BUpDef _ dBase body) -> DSCInlinedUp dBase body
                Just _ -> DSCNone
                Nothing -> case Map.lookup (idName v) (stLocalDefs st) of
                    Just (w, rhs, _)
                        | idName w `Set.member` stPinnedDefs st -> DSCInlinedLocal w rhs
                        | isJust (sourceTableId_maybe w) ->
                            DSCSlot (DeclSlotId w (nameModOf curMod (idName w)) (getOccString w))
                        | otherwise -> DSCNone
                    Nothing -> case sourceTableId_maybe v of
                        Just tc
                            | Map.member (tyConName tc) (stLocalSourceTcs st)
                            , not (idName v `Set.member` stPinnedDefs st) ->
                                DSCSlot (DeclSlotId v (nameModOf curMod (idName v)) (getOccString v))
                        _ -> DSCNone
        slotWork (DeclSlotId v _ _) = [DSWType (idType v)]
        slotWork (DeclSlotUp m occ ty) = case lookupUpIdx m occ of
            Just idx -> [DSWUpTy (idx + 1) ty]
            Nothing -> []
        slotWork (DeclSlotType v _) = [DSWType (tyVarKind v)]
        keyOfTcMask tc mask
            | all isNothing mask =
                pure (Just (DKTyCon (nameModOf curMod (tyConName tc)) (getOccString (tyConName tc)) (replicate (length mask) Nothing)))
            | otherwise = do
                res <-
                    tryM $
                        mapM
                            ( traverse $ \rk -> do
                                k <- trKind [] rk
                                dks <- M (\s -> Right (stDeclKeys s, s))
                                either failM pure (encodeNamedKind dks k)
                            )
                            mask
                pure $ case res of
                    Right mkey -> Just (DKTyCon (nameModOf curMod (tyConName tc)) (getOccString (tyConName tc)) mkey)
                    Left _ -> Nothing
        sameSlot (DeclSlotId v1 _ _) (DeclSlotId v2 _ _) = idName v1 == idName v2
        sameSlot (DeclSlotUp m1 o1 _) (DeclSlotUp m2 o2 _) = m1 == m2 && o1 == o2
        sameSlot _ _ = False
        insertSlot found slot = do
            k <- maybe (failM "lexical type parameter in top-level slot discovery") pure (declSlotKey slot)
            case Map.lookup k found of
                Nothing -> pure (Map.insert k slot found, True)
                Just prev
                    | sameSlot prev slot -> pure (found, False)
                    | otherwise -> failM ("ambiguous declaration slot key: " ++ fst k ++ "." ++ snd k)
        runDfs followSlotTypes initialWork =
            go Set.empty Set.empty Set.empty Map.empty initialWork
          where
            go _ _ _ found [] = pure found
            go visTcs visInl visUp found (work : rest) = case work of
                DSWDecl tc mask
                    | tyConName tc `Set.member` visTcs -> go visTcs visInl visUp found rest
                    | otherwise ->
                        let ts = declTypesFor families tc mask
                         in go (Set.insert (tyConName tc) visTcs) visInl visUp found (map DSWType ts ++ rest)
                DSWUpExpr baseOff body ->
                    go visTcs visInl visUp found (DSWUpTy baseOff (TTm body) : rest)
                DSWUpTy baseOff ty ->
                    let baseEnv = drop baseOff topEnv
                        idxs = [baseOff + j | j <- freeIndices baseEnv ty, not ((baseOff + j) `Set.member` visUp)]
                        visUp' = foldr Set.insert visUp idxs
                     in stepUpIdxs visTcs visInl visUp' found idxs rest
                DSWType ty ->
                    let (tcApps, fvs, coTys) = typeSlotRefs ty
                     in stepVars visTcs visInl visUp found fvs (map DSWType coTys ++ rest) tcApps
            stepUpIdxs visTcs visInl visUp found [] rest =
                go visTcs visInl visUp found rest
            stepUpIdxs visTcs visInl visUp found (topIdx : more) rest = case drop topIdx topEnv of
                (BVar w : _) -> do
                    let slot = DeclSlotId w (nameModOf curMod (idName w)) (getOccString w)
                    (found', isNew) <- insertSlot found slot
                    let extra = [DSWType (idType w) | followSlotTypes && isNew]
                    stepUpIdxs visTcs visInl visUp found' more (extra ++ rest)
                (BUpSlot m occ ty' : _) -> do
                    let slot = DeclSlotUp m occ ty'
                    (found', isNew) <- insertSlot found slot
                    let extra = [DSWUpTy (topIdx + 1) ty' | followSlotTypes && isNew]
                    stepUpIdxs visTcs visInl visUp found' more (extra ++ rest)
                (BUpDef _ dBase body : _) ->
                    stepUpIdxs visTcs visInl visUp found more (DSWUpExpr (length topEnv - dBase) body : rest)
                (BDef w rhs _ : _) ->
                    stepInlined visTcs visInl visUp found w rhs $ \visInl' extra ->
                        stepUpIdxs visTcs visInl' visUp found more (extra ++ rest)
                _ -> stepUpIdxs visTcs visInl visUp found more rest
            stepInlined _ visInl _ _ w rhs k
                | idName w `Set.member` visInl = k visInl []
                | otherwise =
                    let tcs = exprTyCons rhs ++ exprCoTyCons True rhs
                        varIds = [u | nm <- exprAllVarNames rhs, Just u <- [lookupAnyId nm]]
                        extra = DSWType (idType w) : map (DSWType . idType) varIds ++ [DSWDecl tc (replicate (length (tyConTyVars tc)) Nothing) | tc <- tcs, isAlgTyCon tc || isTypeFamilyTyCon tc]
                        tcSlotWork = [DSWType (R.TyConApp tc []) | tc <- tcs, isTypeFamilyTyCon tc]
                        varWork = [DSWType (R.TermVarTy u) | u <- varIds]
                     in k (Set.insert (idName w) visInl) (tcSlotWork ++ varWork ++ extra)
            lookupAnyId nm =
                case find (\case BVar u -> idName u == nm; BDef u _ _ -> idName u == nm; BUpDef u _ _ -> idName u == nm; _ -> False) topEnv of
                    Just (BVar u) -> Just u
                    Just (BDef u _ _) -> Just u
                    Just (BUpDef u _ _) -> Just u
                    _ -> (\(u, _, _) -> u) <$> Map.lookup nm (stLocalDefs st)
            stepVars visTcs visInl visUp found [] rest tcApps =
                stepTcApps visTcs visInl visUp found tcApps rest
            stepVars visTcs visInl visUp found (v : vs) rest tcApps = case classifyId v of
                DSCNone -> stepVars visTcs visInl visUp found vs rest tcApps
                DSCSlot slot -> do
                    (found', isNew) <- insertSlot found slot
                    let extra = if followSlotTypes && isNew then slotWork slot else []
                    stepVars visTcs visInl visUp found' vs (extra ++ rest) tcApps
                DSCInlinedLocal w rhs ->
                    stepInlined visTcs visInl visUp found w rhs $ \visInl' extra ->
                        stepVars visTcs visInl' visUp found vs (extra ++ rest) tcApps
                DSCInlinedUp dBase body ->
                    stepVars visTcs visInl visUp found vs (DSWUpExpr (length topEnv - dBase) body : rest) tcApps
            stepTcApps visTcs visInl visUp found [] rest =
                go visTcs visInl visUp found rest
            stepTcApps visTcs visInl visUp found ((tc, args) : more) rest = case resolveSourceTc tc of
                Just v -> case classifyId v of
                    DSCNone -> stepTcApps visTcs visInl visUp found more rest
                    DSCSlot slot -> do
                        (found', isNew) <- insertSlot found slot
                        let extra = if followSlotTypes && isNew then slotWork slot else []
                        stepTcApps visTcs visInl visUp found' more (extra ++ rest)
                    DSCInlinedLocal w rhs ->
                        stepInlined visTcs visInl visUp found w rhs $ \visInl' extra ->
                            stepTcApps visTcs visInl' visUp found more (extra ++ rest)
                    DSCInlinedUp dBase body ->
                        stepTcApps visTcs visInl visUp found more (DSWUpExpr (length topEnv - dBase) body : rest)
                Nothing -> case lookupUpSlotTc topEnv tc of
                    Just (idx, upTy) -> do
                        let tcNm = tyConName tc
                            occ = fromMaybe (getOccString tcNm) (stripPrefix "T:" (getOccString tcNm))
                            m = nameModOf curMod tcNm
                            slot = DeclSlotUp m occ upTy
                        (found', isNew) <- insertSlot found slot
                        let extra = [DSWUpTy (idx + 1) upTy | followSlotTypes && isNew]
                        stepTcApps visTcs visInl visUp found' more (extra ++ rest)
                    Nothing -> case isPromotedDataCon_maybe tc of
                        Just dc ->
                            let dtc = dataConTyCon dc
                                mask' = maskOf dtc (take (length (tyConTyVars dtc)) args)
                             in visitDecl visTcs visInl visUp found dtc mask' more rest
                        Nothing
                            | isBoxedEqTyCon tc || tc == matchabilityTyCon || isJust (primitiveType tc) ->
                                stepTcApps visTcs visInl visUp found more rest
                            | isAlgTyCon tc || isTypeFamilyTyCon tc ->
                                visitDecl visTcs visInl visUp found tc (maskOf tc args) more rest
                            | otherwise -> stepTcApps visTcs visInl visUp found more rest
            visitDecl visTcs visInl visUp found tc' mask' more rest
                | tyConName tc' `Set.member` visTcs = stepTcApps visTcs visInl visUp found more rest
                | otherwise = do
                    mKey <- keyOfTcMask tc' mask'
                    case mKey >>= (`Map.lookup` stIndex st) of
                        Just i'
                            | Just cached <- IntMap.lookup i' (stDeclSlots st) -> do
                                (found', extra) <-
                                    foldM
                                        ( \(fAcc, wAcc) s -> do
                                            (fAcc', isNew) <- insertSlot fAcc s
                                            let w' = if followSlotTypes && isNew then slotWork s ++ wAcc else wAcc
                                            pure (fAcc', w')
                                        )
                                        (found, [])
                                        cached
                                stepTcApps visTcs visInl visUp found' more (extra ++ rest)
                            | Just existingDecl <- Map.lookup i' (stDecls st)
                            , length (declParamKinds existingDecl) == length (filter isNothing mask') ->
                                stepTcApps visTcs visInl visUp found more rest
                        _ -> stepTcApps visTcs visInl visUp found more (DSWDecl tc' mask' : rest)
    foundMap <- runDfs True [DSWDecl rootTc rootMask]
    case Map.toList foundMap of
        [] -> pure []
        [(_, s)] -> pure [s]
        entries -> do
            let allKeys = Map.keysSet foundMap
            depPairs <- forM entries $ \(k, slot) -> do
                depMap <- runDfs True (slotWork slot)
                let deps = Set.intersection allKeys (Map.keysSet depMap)
                when (k `Set.member` deps) $
                    failM ("cyclic declaration slot dependency: " ++ fst k ++ "." ++ snd k)
                pure (k, deps)
            let inDeg0 = Map.fromList [(k, Set.size ds) | (k, ds) <- depPairs]
                revEdges =
                    Map.fromListWith
                        (++)
                        [(d, [k]) | (k, ds) <- depPairs, d <- Set.toList ds]
                ready0 = Set.fromList [k | (k, deg) <- Map.toList inDeg0, deg == 0]
                kahn ready inDeg acc
                    | Set.null ready = reverse acc
                    | otherwise =
                        let (k, ready1) = Set.deleteFindMin ready
                            (ready2, inDeg') =
                                foldl
                                    ( \(rAcc, dAcc) nxt ->
                                        let deg' = Map.findWithDefault 1 nxt dAcc - 1
                                            dAcc' = Map.insert nxt deg' dAcc
                                            rAcc' = if deg' == 0 then Set.insert nxt rAcc else rAcc
                                         in (rAcc', dAcc')
                                    )
                                    (ready1, inDeg)
                                    (Map.findWithDefault [] k revEdges)
                         in kahn ready2 inDeg' (k : acc)
                orderedKeys = kahn ready0 inDeg0 []
            unless (length orderedKeys == length entries) $
                failM ("cyclic declaration slot dependencies for " ++ pp rootTc)
            pure [foundMap Map.! k | k <- orderedKeys]

{- | Translate leading Form A declaration slot kinds in canonical telescope order.
Returns the translated 'KTy' kinds (outermost first) and the reversed slot environment.
-}
trDeclSlotKinds :: [DeclSlot] -> M ([Kind], [Bnd])
trDeclSlotKinds slots = do
    st <- M (\s -> Right (s, s))
    let topEnv = stTopEnv st
        curMod = stModuleName st
        topKeyOf (BVar w) = Just (nameModOf curMod (idName w), getOccString w)
        topKeyOf (BUpSlot m occ _) = Just (m, occ)
        topKeyOf _ = Nothing
        lookupUpIdx m occ = go 0 topEnv
          where
            go _ [] = Nothing
            go i (BUpSlot m' occ' _ : _) | m' == m && occ' == occ = Just i
            go i (_ : rest) = go (i + 1) rest
        step (ksRev, envAcc, keyPos, j) slot = do
            (k, ty) <- case slot of
                DeclSlotType{} -> failM "lexical type parameter in top-level slot telescope"
                DeclSlotId v m occ -> (,) (m, occ) <$> trLiftedTy envAcc (idType v)
                DeclSlotUp m occ tyInBase -> do
                    t <-
                        if isClosedTy tyInBase
                            then pure tyInBase
                            else case lookupUpIdx m occ of
                                Nothing -> failM ("upstream declaration slot missing from top-level environment: " ++ m ++ "." ++ occ)
                                Just idx -> do
                                    let baseEnv = drop (idx + 1) topEnv
                                        slotMap =
                                            IntMap.fromList
                                                [ (oldIdx, j - 1 - pos)
                                                | (oldIdx, bnd) <- zip [0 ..] baseEnv
                                                , Just k' <- [topKeyOf bnd]
                                                , Just pos <- [Map.lookup k' keyPos]
                                                ]
                                    remapTy (length baseEnv) j slotMap tyInBase
                    pure ((m, occ), t)
            pure (KTy ty : ksRev, declSlotBnd slot : envAcc, Map.insert k j keyPos, j + 1)
    (ksRev, slotEnv, _, _) <- foldM step ([], [], Map.empty, 0) slots
    pure (reverse ksRev, slotEnv)

{- | The signature index and leading Form A value slots of a datatype, newtype,
or type family with the given kind-instantiation mask.
See Note [Form A declarations over slots].
-}
tyConInfoMasked :: TyCon -> [Maybe R.Type] -> M (Int, [DeclSlot])
tyConInfoMasked tc _ | tc == matchabilityTyCon = failM "generic datatype operation on Matchability"
tyConInfoMasked tc mask
    | [Just a, Just p] <- mask
    , Just (family, captures) <- retainedSigmaMask tc a p =
        trRetainedSigma tc mask a family captures
tyConInfoMasked tc mask = do
    unless (length mask == length (tyConTyVars tc)) $
        failM ("type argument count mismatch for " ++ pp tc)
    key <- kindMaskedDeclKey tc mask
    known <- M (\s -> Right (Map.lookup key (stIndex s), s))
    case known of
        Just i -> do
            cached <- M (\s -> Right (IntMap.lookup i (stDeclSlots s), s))
            case cached of
                Just slots -> pure (i, slots)
                Nothing -> do
                    mDecl <- M (\s -> Right (Map.lookup i (stDecls s), s))
                    decl <- maybe (failM ("declaration in progress without slot info: " ++ pp tc)) pure mDecl
                    checkCachedWorkerLayout tc mask decl
                    let declKs = declParamKinds decl
                        nValParams = length (filter isNothing mask)
                        extra = length declKs - nValParams
                    when (extra < 0) $
                        failM ("upstream declaration has fewer parameters than expected: " ++ pp tc)
                    if extra == 0
                        then do
                            M (\s -> Right ((), s{stDeclSlots = IntMap.insert i [] (stDeclSlots s)}))
                            checkCachedDeclaration tc mask [] decl
                            pure (i, [])
                        else do
                            slots <- computeDeclSlots tc mask
                            unless (length slots == extra) $
                                failM ("upstream declaration slot count mismatch for " ++ pp tc)
                            M (\s -> Right ((), s{stDeclSlots = IntMap.insert i slots (stDeclSlots s)}))
                            (slotKs, _) <- trDeclSlotKinds slots
                            unless (take extra declKs == slotKs) $
                                failM ("upstream declaration slot kinds disagree with .ohs signature for " ++ pp tc)
                            checkCachedDeclaration tc mask slots decl
                            pure (i, slots)
        Nothing -> do
            slots <- if isBoxedEqTyCon tc then pure [] else computeDeclSlots tc mask
            i <- M $ \s ->
                let i = stNext s
                 in Right
                        ( i
                        , s
                            { stIndex = Map.insert key i (stIndex s)
                            , stDeclKeys = IntMap.insert i key (stDeclKeys s)
                            , stDeclSlots = IntMap.insert i slots (stDeclSlots s)
                            , stNext = i + 1
                            }
                        )
            decl <- trDeclMasked tc mask slots
            M (\s -> Right ((), s{stDecls = Map.insert i decl (stDecls s)}))
            pure (i, slots)

-- | The key for an ordinary declaration with its native kind mask.
kindMaskedDeclKey :: TyCon -> [Maybe R.Type] -> M DeclKey
kindMaskedDeclKey tc mask = do
    mkey <-
        mapM
            ( traverse $ \rk -> do
                k <- trKind [] rk
                dks <- M (\s -> Right (stDeclKeys s, s))
                either failM pure (encodeNamedKind dks k)
            )
            mask
    curMod <- M (\s -> Right (stModuleName s, s))
    pure (DKTyCon (nameModOf curMod (tyConName tc)) (getOccString (tyConName tc)) mkey)

{- Note [Constraint family normalization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Keep the ordinary family table when it translates. If a linked artifact
already supplies the table, check it against the live declaration and
propagate any mismatch. When a fresh table fails to translate, a
constraint application can still use one equation from the live registry.

The accepted equation fixes the classifier and carrier. The object is a
closed first-order type or a variable bound at Type in the current
translation environment. The result has no free variables or nested
family applications in its type arguments. Check kinds and apartness
before translating the result. The importer records the exact native axiom
 and endpoints.
The kernel checks the translated type and its reflexive coercion.
-}

{- | Import the table or select an equation from the live registry.
See Note [Constraint family normalization].
-}
trFamilyApplication :: [Bnd] -> TyCon -> [R.Type] -> [Maybe R.Type] -> M (Either Fam.FamilyUse (Int, [DeclSlot]))
trFamilyApplication env tc args mask
    | not (Fam.constraintNormalizationApplication tc args) = Right <$> tyConInfoMasked tc mask
    | otherwise = do
        key <- kindMaskedDeclKey tc mask
        seeded <- M (\st -> Right (Map.member key (stIndex st), st))
        if seeded
            then Right <$> tyConInfoMasked tc mask
            else do
                ordinary <- tryM (tyConInfoMasked tc mask)
                case ordinary of
                    Right decl -> pure (Right decl)
                    Left err -> do
                        families <- M (\st -> Right (stFamily st, st))
                        case Fam.constraintNormalizationUse families tc args of
                            Right use -> do
                                case args of
                                    [_, _, obj]
                                        | R.TyVarTy v <- coreFullView obj
                                        , not (inScopeAtType v) ->
                                            failM ("constraint object variable is outside its Type scope: " ++ pp v)
                                    _ -> pure ()
                                recordFamilyNormalization tc use
                                pure (Left use)
                            Left _ -> failM err
  where
    inScopeAtType v = case bndOf v env of
        Just (_, BVar binder) -> Var.isTyVar binder && tcIsLiftedTypeKind (tyVarKind binder)
        _ -> False

-- | Prevent reentry into a selected family while translating its dictionary.
trConstraintRhs :: [Bnd] -> Fam.FamilyUse -> M Ty
trConstraintRhs env use =
    withSeen (tyConName (Fam.familyTyCon (Fam.useDecl use))) $
        trLiftedTy env (Fam.useRhs use)

{- Note [Retained Sigma specialization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This slice uses the real Sigma declaration and its lazy Pair worker. Fix
the closed witness domain and the checked codomain family. A captured
Type argument becomes one parameter at KType. The declaration uses the
formal binder from that family. Each application translates its actual
argument in scope. A captured term of a closed algebraic datatype can
also index an equality between that term and the constructor applied to
the returned witness. The open form admits the ordered parameters
@obj, hom, a, b, x@ with @x :: OpCat hom a b@ and witness @hom b a@.
Translate each formal capture kind under its earlier captures. Check the
actual witness domain after substituting the actual captures. Translate
both fields under the formal telescope, including when those actuals
contain a saturated promoted constructor.

The nested isomorphism shape has one outer witness at @hom a b@ and one
inner witness at @hom b a@. The inner family keeps exactly the outer
captures and its witness. Its branch applies the leaf to those variables
in the leaf declaration's order. Check the root and child equations
before translating either field. The newtype uses the ordinary checked
representation axiom on the outer Sigma. Each Sigma retains its own
constructor and declaration key.

A retained match can change the captured term in the result. Translate
nominal congruence with the original branch equality in its given
orientation. Every preceding capture must have reflexive nominal
evidence. The kernel checks both applications of the same declaration.
The outer representational cast still uses 'RCoSub'.

The declaration key uses the full module identity and name of the
codomain. On a linked import, compare both the specialized declaration
and the payload declaration with the live declarations before reuse.
Distinct scoped sum owners have distinct keys.
-}

-- | Lower one checked codomain to an ordinary dependent field telescope.
trRetainedSigma :: TyCon -> [Maybe R.Type] -> R.Type -> TyCon -> [R.Type] -> M (Int, [DeclSlot])
trRetainedSigma sigma mask domain family captures = do
    families <- M (\st -> Right (stFamily st, st))
    dc <- either failM pure (Fam.retainedSigmaCon families sigma)
    (params, witnessDomain) <- retainedSigmaTelescope family captures domain
    (kinds, scope) <- trParamKinds TySubst.emptySubst params
    md <- maybe (failM "scoped sum codomain has no defining module") pure (nameModule_maybe (tyConName family))
    sigMod <- maybe (failM "Sigma has no defining module") pure (nameModule_maybe (tyConName sigma))
    let modName = moduleNameString (moduleName md)
        slots = zipWith DeclSlotType params captures
        tag = "retained-sigma:" ++ moduleStableString sigMod ++ ":" ++ moduleStableString md ++ ":" ++ getOccString (tyConName family)
        key = DKSynth modName tag
    fields <- trSlotsMasked slots mask dc
    dom <- trLiftedTy scope witnessDomain
    case fields of
        [SField TMultMany w, SField TMultOne _] | w == dom -> pure ()
        _ -> failM "retained Sigma does not have the lifted Many witness and One payload"
    let decl = MkDecl kinds [MkCon fields]
    known <- M (\st -> Right (Map.lookup key (stIndex st), st))
    i <- case known of
        Just j -> do
            cached <- M (\st -> Right (Map.lookup j (stDecls st), st))
            unless (cached == Just decl) $ failM "upstream .ohs retained Sigma declaration disagrees with live GHC"
            pure j
        Nothing -> allocDeclWithKey key decl
    pure (i, slots)

-- | Check each capture and the witness domain at the actual instantiation.
retainedSigmaTelescope :: TyCon -> [R.Type] -> R.Type -> M ([Var], R.Type)
retainedSigmaTelescope family captures domain = do
    (_, binders, _, _) <- checkedSumEquation family
    (params, witness) <- case reverse binders of
        w : reversedPrefix -> pure (reverse reversedPrefix, w)
        [] -> failM "retained Sigma codomain has no witness"
    either failM pure (Fam.checkArgumentKinds params captures)
    let abstractDomain = tyVarKind witness
    unless (eqType domain (TySubst.substTy (TySubst.zipTvSubst params captures) abstractDomain)) $
        failM "retained Sigma witness domain differs from its codomain"
    pure (params, abstractDomain)

-- | Check a direct witness payload or the authenticated inner Sigma.
checkedSumEquation :: TyCon -> M (Name, [Var], TyCon, R.Type)
checkedSumEquation family = do
    families <- M (\st -> Right (stFamily st, st))
    (ax, binders, rhs) <- maybe (failM "scoped sum codomain has no live single equation") pure (Fam.scopedSumBranch families family)
    case splitTyConApp_maybe (coreFullView rhs) of
        Just (payload, [domain, codomain])
            | [obj, b, a, hom, to] <- binders
            , categoryScope obj a b
            , homApp hom a b (tyVarKind to)
            , homApp hom b a domain
            , Just (inner, captures) <- retainedSigmaMask payload domain codomain
            , eqTypes captures (map R.TyVarTy binders)
            , Fam.scopedSumOwner inner == Just (tyConName family) -> do
                _ <- either failM pure (Fam.retainedSigmaCon families payload)
                (_, innerBinders, innerRhs) <-
                    maybe (failM "retained Sigma child does not belong to this root") pure (Fam.scopedSumBranch families inner)
                case splitTyConApp_maybe (coreFullView innerRhs) of
                    Just (_, innerArgs) | inversePayload innerBinders innerArgs -> pure (ax, binders, payload, rhs)
                    _ -> failM "retained Sigma child does not preserve the inverse witness indices"
        Just (payload, args)
            | eligibleArgs binders args
            , isAlgTyCon payload && not (isNewTyCon payload || isClassTyCon payload || isCoinductiveTyCon payload || isTypeDataTyCon payload)
            , length (tyConTyVars payload) == length args -> do
                either failM pure (Fam.checkArgumentKinds (tyConTyVars payload) args)
                pure (ax, binders, payload, rhs)
        _ -> failM "retained sum equation needs an algebraic payload indexed by its witness"
  where
    eligibleArgs [w] [R.TyVarTy v] = v == w
    eligibleArgs [w] [fixed, R.TyVarTy v] = v == w && isJust (Fam.monomorphicDatatype fixed)
    eligibleArgs [a, w] [R.TyVarTy first, R.TyVarTy second] =
        a == first && w == second && tcIsLiftedTypeKind (tyVarKind a)
    eligibleArgs [x, w] [carrier, R.TyVarTy original, other] =
        isJust (Fam.monomorphicDatatype carrier) && matchingField x w carrier original other
    eligibleArgs [obj, hom, a, b, x, w] [carrier, R.TyVarTy original, other]
        | Fam.scopedSumOwner family == Just (tyConName family)
        , categoryScope obj a b
        , homApp hom b a (tyVarKind w)
        , Just (_, prefix) <- splitTyConApp_maybe (coreFullView carrier)
        , eqTypes prefix (map R.TyVarTy [obj, hom, a, b]) =
            matchingField x w carrier original other
    eligibleArgs binders args = Fam.scopedSumOwner family /= Just (tyConName family) && inversePayload binders args
    categoryScope obj a b =
        tcIsLiftedTypeKind (tyVarKind obj)
            && eqType (tyVarKind a) (R.TyVarTy obj)
            && eqType (tyVarKind b) (R.TyVarTy obj)
    homApp hom a b t =
        let (h, ix) = splitAppTys (coreFullView t)
         in eqType h (R.TyVarTy hom) && eqTypes ix (map R.TyVarTy [a, b])
    inversePayload [obj, b, a, hom, to, from] args =
        categoryScope obj a b
            && homApp hom a b (tyVarKind to)
            && homApp hom b a (tyVarKind from)
            && eqTypes args (map R.TyVarTy [obj, hom, a, b, to, from])
    inversePayload _ _ = False
    matchingField x w carrier original other =
        x == original
            && carrier `eqType` tyVarKind x
            && case capturedSumConstructor carrier other of
                Just (R.TyVarTy field) -> field == w
                _ -> False

-- | Apply the exact nominal sum equation at its well-kinded arguments.
trScopedSum :: [Bnd] -> TyCon -> [R.Type] -> M Ty
trScopedSum env family args = withSeen (tyConName family) $ do
    (_, binders, tc, rhs) <- checkedSumEquation family
    either failM pure (Fam.checkArgumentKinds binders args)
    let actual = TySubst.substTy (TySubst.zipTvSubst binders args) rhs
    case splitTyConApp_maybe (coreFullView actual) of
        -- trTy checks the nested declaration using trRetainedSigma.
        Just (_, [a, p]) | Just _ <- retainedSigmaMask tc a p -> pure ()
        Just (_, payloadArgs) -> do
            let mask = maskOf tc payloadArgs
            (d, slots) <- tyConInfoMasked tc mask
            unless (null slots) $ failM "retained sum payload has captured declaration slots"
            cached <- M (\st -> Right (Map.lookup d (stDecls st), st))
            live <- trDeclMasked tc mask slots
            unless (cached == Just live) $ failM "upstream .ohs retained Sigma payload declaration disagrees with live GHC"
        Nothing -> failM "retained sum payload changed its algebraic head"
    trTy env actual

-- | Check that a datatype, newtype, type-class dictionary, or boxed equality is in the subset.
supportedTyCon :: TyCon -> M ()
supportedTyCon tc =
    unless (isAlgTyCon tc) $ failM ("not an algebraic datatype: " ++ pp tc)

-- | Check that a type constructor is an algebraic datatype or boxed equality (not a newtype).
supportedAlgTyCon :: TyCon -> M ()
supportedAlgTyCon tc = do
    supportedTyCon tc
    when (isNewTyCon tc) $ failM ("newtype where an algebraic datatype is required: " ++ pp tc)

-- | Translate a kind in scope @env@: 'Type', a @Type@-returning kind arrow ('KFun'), or any type @a@ of kind 'Type' ('KTy').
trKind :: [Bnd] -> R.Type -> M Kind
trKind env k = inTypeContext (trKind' env k)

trKind' :: [Bnd] -> R.Type -> M Kind
trKind' env k
    | Just k' <- coreView k = trKind' env k'
    | isLiftedTypeKind k = pure KType
    | k `eqType` liftedSoloKind = pure (KUnboxed LiftedSoloRep)
    | R.TyConApp tc [r] <- k, tc == tYPETyCon, eqType r unliftedRepTy = pure (KUnboxed BoxedUnliftedRep)
    | R.TyConApp tc [r] <- k, tc == tYPETyCon, eqType r intRepDataConTy = pure (KUnboxed IntRep)
    | R.TyConApp tc [r] <- k, tc == tYPETyCon, eqType r wordRepDataConTy = pure (KUnboxed WordRep)
    | R.TyConApp tc [r] <- k, tc == tYPETyCon, eqType r floatRepDataConTy = pure (KUnboxed FloatRep)
    | R.TyConApp tc [r] <- k, tc == tYPETyCon, eqType r doubleRepDataConTy = pure (KUnboxed DoubleRep)
    | isTypeRetGhcKind k = case k of
        R.FunTy R.FTF_T_T m _ k1 k2 -> KFun <$> trMatchFlag env m <*> trKind' env k1 <*> trKind' (BAnon : env) k2
        R.FunTy R.FTF_C_T _ _ cty k2
            | Just (l, r) <- eqSides cty -> do
                _ <- trKind env (typeKind l)
                _ <- trKind env (typeKind r)
                KCoFun <$> trTy env l <*> trTy env r <*> trKind' (BAnon : env) k2
        R.ForAllTy m (Bndr v _) k2
            | not (isCoVar v) -> KFun <$> trMatchFlag env m <*> trKind' env (tyVarKind v) <*> trKind' (BVar v : env) k2
            | isCoVar v
            , Just (l, r) <- eqSides (varType v) -> do
                _ <- trKind env (typeKind l)
                _ <- trKind env (typeKind r)
                KCoFun <$> trTy env l <*> trTy env r <*> trKind' (BVar v : env) k2
        R.DepFunTy Var.DepFunVisible b k2 -> do
            checkRetType Var.DepFunVisible b k2
            KFun unmatchableTy <$> (KTy <$> trTy env (idType b)) <*> trKind' (BVar b : env) k2
        R.DepFunTy{} -> failM ("invisible retained binder in a function kind: " ++ pp k)
        _ -> failM ("unsupported kind: " ++ pp k)
    | otherwise = KTy <$> trTy env k

-- | Identify the two wired-in data constructors by identity.
matchLiteral :: DataCon -> Maybe MatchFlag
matchLiteral dc
    | dc == matchableDataCon = Just Matchable
    | dc == unmatchableDataCon = Just Unmatchable
    | otherwise = Nothing

-- | Use the same intrinsic type for metadata, ordinary type arguments and indices.
matchBuiltinTy :: TyCon -> Maybe Ty
matchBuiltinTy tc
    | tc == matchabilityTyCon = Just TMatchability
    | tc == multiplicityTyCon = Just TMultiplicity
    | tc == Size.sizeTyCon = Just TSize
    | tc == Size.extSizeTyCon = Just TExtSize
    | tc == Size.size0TyCon = Just TSize0
    | tc == Size.inftyTyCon = Just TSizeInfty
    | Just dc <- isPromotedDataCon_maybe tc = case () of
        _
            | Just flag <- matchLiteral dc -> Just (TTm (EMatch flag))
            | dc == oneDataCon -> Just TMultOne
            | dc == manyDataCon -> Just TMultMany
            | otherwise -> Nothing
    | otherwise = Nothing

-- | Translate a GHC termination mode to kernel 'TermMode'.
trTermMode :: Var.TerminationMode -> TermMode
trTermMode Var.ProgrammaticMode = ModeP
trTermMode Var.LogicalMode = ModeL

-- | Translate a GHC size kind (@Size@ or @ExtSize@) to kernel 'SizeSort'.
trSizeSort :: R.Kind -> M SizeSort
trSizeSort k
    | Size.isSizeKind k = pure SortSize
    | Size.isExtSizeKind k = pure SortExtSize
    | otherwise = failM ("unsupported size kind: " ++ pp k)

-- | Translate GHC's wired-in size ordering relation to kernel 'SizeOrdRel'.
trSizeOrdRel :: Size.SizeOrdRel -> SizeOrdRel
trSizeOrdRel Size.SizeLt = SizeLt
trSizeOrdRel Size.SizeLe = SizeLe

-- | Translate a multiplicity type in the telescope that binds its free variables.
trMultTy :: [Bnd] -> R.Type -> M Ty
trMultTy env w
    | isMultiplicityTy (typeKind w) = trTy env w
    | otherwise = failM ("multiplicity metadata of the wrong kind: " ++ pp w)

-- | Translate a strictly equational nominal multiplicity coercion.
trMultCo :: [Bnd] -> R.Coercion -> M Co
trMultCo env co = do
    unless (coercionRole co == R.Nominal) $
        failM ("non-nominal multiplicity coercion: " ++ pp co)
    let Pair l r = coercionKind co
    unless (isMultiplicityTy (typeKind l) && isMultiplicityTy (typeKind r)) $
        failM ("multiplicity coercion of the wrong kind: " ++ pp co)
    trCo env co

-- | Translate the flag in the telescope that binds its free variables.
trMatchFlag :: [Bnd] -> R.Type -> M Ty
trMatchFlag env m
    | typeKind m `eqType` matchabilityTy = trTy env m
    | otherwise = failM ("arrow metadata of the wrong kind: " ++ pp m)

{- | Congruence requires the same translated flag on both sides.
| Translate a nominal matchability coercion whose translated endpoints match.
-}
trMatchFlagCo :: [Bnd] -> R.Coercion -> M Ty
trMatchFlagCo env co = do
    unless (coercionRole co == R.Nominal) $ failM ("unequal or non-nominal arrow matchability: " ++ pp co)
    _ <- trCo env co
    let Pair left right = coercionKind co
    m <- trMatchFlag env left
    n <- trMatchFlag env right
    unless (m == n) $ failM ("unequal or non-nominal arrow matchability: " ++ pp co)
    pure m

-- | Translate a value type in a position where the kernel requires 'KType'.
trLiftedTy :: [Bnd] -> R.Type -> M Ty
trLiftedTy env t
    | isLiftedTypeKind (typeKind t) = trTy env t
    | otherwise = failM ("value type requires a lifted representation: " ++ pp t)

-- | Direct retained types must satisfy the binder checks performed by Core Lint.
checkRetType :: Var.DepFunTyFlag -> Id -> R.Type -> M ()
checkRetType vis b body = do
    unless (isNativeOpaqueValueId b && typeKind body `eqType` liftedTypeKind) $
        failM "retained type requires a lifted runtime binder and result"
    unless (Var.isInvisibleDepFunFlag vis || b `elemVarSet` tyCoVarsOfType body) $
        failM "vacuous visible retained function type"

-- | Preserve the source visibility and specificity of a retained value binder.
trRetVis :: Var.DepFunTyFlag -> RetVis
trRetVis (Var.VisibleDepFun _) = Required
trRetVis (Var.InvisibleDepFun _ Var.SpecifiedSpec) = Specified
trRetVis (Var.InvisibleDepFun _ Var.InferredSpec) = Inferred

-- | Translate a type.
trTy :: [Bnd] -> R.Type -> M Ty
trTy env t = inTypeContext (trTy' env t)

trTy' :: [Bnd] -> R.Type -> M Ty
trTy' env t
    | Just l <- literalIndex t = TTm . ELit <$> l
    | t `eqType` unboxedUnitTy = pure (TPrim PUnit)
    | Just field <- liftedSoloField t = TSolo <$> trLiftedTy env field
    | Just t' <- coreView t = trTy' env t'
trTy' env t = case t of
    R.TyConApp tc [] | Just t0 <- matchBuiltinTy tc -> pure t0
    R.TyConApp tc [p, q] | tc `hasKey` multMulTyConKey -> TMultMul <$> trMultTy env p <*> trMultTy env q
    R.TyConApp tc [i] | tc == Size.sizeUpTyCon -> TSizeUp <$> trTy env i
    R.TyConApp tc [i, j] | tc == Size.sizeMaxTyCon -> TSizeMax <$> trTy env i <*> trTy env j
    R.TyConApp tc [i] | tc == Size.finTyCon -> TSizeFin <$> trTy env i
    R.TyConApp tc [k, i, j] | tc == Size.sizeLtTyCon -> TSizeLt <$> trSizeSort k <*> trTy env i <*> trTy env j
    R.TyConApp tc [k, i, j] | tc == Size.sizeLeTyCon -> TSizeLe <$> trSizeSort k <*> trTy env i <*> trTy env j
    R.TyConApp tc [rep, a, b] | tc == Size.sizeSubTyCon -> do
        unless (rep `eqType` liftedRepTy) $ failM ("non-lifted SizeSub# representation: " ++ pp t)
        TSizeSub <$> trLiftedTy env a <*> trLiftedTy env b
    R.TyConApp tc [k, i, fn] | tc == Size.delayedTyCon -> TDelayed <$> trSizeSort k <*> trTy env i <*> trTy env fn
    R.TyVarTy v -> var v
    R.TermVarTy x -> termVar x
    R.FunTy af m mult a r
        | isKernelArrFlag af a -> TArr (trTermMode (Var.funTyTermMode af)) <$> trMatchFlag env m <*> trMultTy env mult <*> trLiftedTy env a <*> trTy env r
        | (af == R.FTF_C_T || af == R.FTF_C_C)
        , Size.isSizePredTy a -> do
            flag <- trMatchFlag env m
            unless (flag == unmatchableTy) $ failM ("matchable size constraint arrow: " ++ pp t)
            TSizeArr <$> trTy env a <*> trTy env r
        | (af == R.FTF_C_T || af == R.FTF_C_C)
        , Just (l, rt) <- eqSides a -> do
            flag <- trMatchFlag env m
            unless (flag == unmatchableTy) $ failM ("matchable constraint arrow: " ++ pp t)
            _ <- trKind env (typeKind l)
            _ <- trKind env (typeKind rt)
            TCoArr <$> trTy env l <*> trTy env rt <*> trTy (BAnon : env) r
        | (af == R.FTF_C_T || af == R.FTF_C_C)
        , Just (R.Representational, l, rt) <- getEqPredTys_maybe a -> do
            flag <- trMatchFlag env m
            unless (flag == unmatchableTy) $ failM ("matchable constraint arrow: " ++ pp t)
            TCoArrR <$> trLiftedTy env l <*> trLiftedTy env rt <*> trTy (BAnon : env) r
        | otherwise -> failM ("constraint arrow: " ++ pp t)
    R.DepDictTy b body -> do
        unless (isNativeClassDictionaryId b && typeKind body `eqType` liftedTypeKind) $
            failM ("invalid dependent dictionary binder: " ++ pp b)
        TPi ModeP Dictionary <$> trMultTy env (Var.idMult b) <*> trTy env (idType b) <*> trLiftedTy (BVar b : env) body
    R.ClassAppTy{} -> callTy env t
    R.DepFunTy vis b body -> do
        checkRetType vis b body
        mkRetFun (trTermMode (Var.depFunTermMode vis)) (trRetVis vis) <$> trMultTy env (Var.idMult b) <*> trLiftedTy env (idType b) <*> trLiftedTy (BVar b : env) body
    R.ExistsTy flag v body -> TExists (trExistsFlag flag) <$> trKind env (tyVarKind v) <*> trTy (BVar v : env) body
    R.ForAllTy m (Bndr v _) body
        | isCoVar v
        , Just (l, r) <- eqSides (varType v) -> do
            flag <- trMatchFlag env m
            unless (flag == unmatchableTy) $ failM ("matchable coercion forall: " ++ pp t)
            _ <- trKind env (typeKind l)
            _ <- trKind env (typeKind r)
            TCoArr <$> trTy env l <*> trTy env r <*> trTy (BVar v : env) body
    R.ForAllTy m (Bndr v _) body
        | isCoVar v
        , Just (R.Representational, l, r) <- getEqPredTys_maybe (varType v) -> do
            flag <- trMatchFlag env m
            unless (flag == unmatchableTy) $ failM ("matchable coercion forall: " ++ pp t)
            TCoArrR <$> trLiftedTy env l <*> trLiftedTy env r <*> trTy (BVar v : env) body
    R.ForAllTy m (Bndr v fl) body -> do
        flag <- trMatchFlag env m
        when (isCoVar v) $ failM ("forall over a coercion: " ++ pp t)
        k <- trKind env (tyVarKind v)
        TAll (trTermMode (Var.forAllTermMode fl)) flag k <$> trTy (BVar v : env) body
    R.TyConApp tc [] | Just p <- primitiveType tc -> pure (TPrim p)
    R.TyConApp tc args
        | Fam.scopedSumHead tc, length args == length (tyConTyVars tc) -> trScopedSum env tc args
    R.TyConApp tc args -> do
        mf <- sourceFun env tc
        case mf of
            Just _ -> callTy env t
            Nothing
                | isJust (lookupUpSlotTc env tc) -> callTy env t
                | Just getB <- lambdaFamily tc -> getB >>= \b -> reflect <$> lambdaApp env tc b args
                | Fam.promotedResultFamily tc args -> do
                    (use, _, _) <- trPromotedFamilyUse tc args
                    trTy env (Fam.useRhs use)
                | Fam.appliedPromotedResultFamily tc args -> do
                    use <- trAppliedPromotedFamilyUse tc args
                    trTy env (Fam.useRhs use)
                | isTypeFamilyTyCon tc -> do
                    let mask = maskOf tc args
                    unless (length args == length mask) (failM ("unsaturated or oversaturated family: " ++ pp tc))
                    checkFamilyClassifierMask tc args mask
                    resolved <- trFamilyApplication env tc args mask
                    case resolved of
                        Left use -> trConstraintRhs env use
                        Right (f, declSlots) -> do
                            slotArgs <- mapM (slotArgIn env) declSlots
                            TFam (nat f) . (slotArgs ++) <$> mapM (trTy env) (unmasked mask args)
            Nothing -> case isPromotedDataCon_maybe tc of
                Just dc | not (isVanillaDataCon dc) -> reflect <$> promotedGadt env tc dc args t
                Just dc -> do
                    let dtc = dataConTyCon dc
                        ntvs = length (tyConTyVars dtc)
                        (paramArgs, fieldArgs) = splitAt ntvs args
                    supportedAlgTyCon dtc
                    unless (isVanillaDataCon dc && not (retainedTele dc)) $
                        failM ("promoted non-vanilla constructor: " ++ pp dc)
                    unless (length paramArgs == ntvs && length fieldArgs == length (dataConOrigArgTys dc)) $
                        failM ("unsaturated promoted constructor: " ++ pp t)
                    let mask = maskOf dtc paramArgs
                    (d, declSlots) <- tyConInfoMasked dtc mask
                    slots <- trSlotsMasked declSlots mask dc
                    slotArgs <- mapM (slotArgIn env) declSlots
                    ts' <- (slotArgs ++) <$> mapM (trTy env) (unmasked mask paramArgs)
                    if any isPrimSlot slots
                        then do
                            es <- mapM (tyExpr env) fieldArgs
                            pure (reflect (ECon (nat d) (nat (dataConTag dc - 1)) ts' (slotOrder slots) [] [] es))
                        else TPro (nat d) (nat (dataConTag dc - 1)) ts' <$> mapM (trTy env) fieldArgs
                Nothing -> do
                    supportedTyCon tc
                    let ntvs = length (tyConTyVars tc)
                    unless (length args <= ntvs) $
                        failM ("over-saturated type constructor: " ++ pp t)
                    let mask = maskOf tc args
                    (d, declSlots) <- tyConInfoMasked tc mask
                    slotArgs <- mapM (slotArgIn env) declSlots
                    tConApp (nat d) . (slotArgs ++) <$> mapM (trTy env) (unmasked mask args)
    R.TermAppTy _ _ -> callTy env t
    R.AppTy f (R.CoercionTy co)
        | isTypeRetGhcKind (typeKind f) -> TCApp <$> trTy env f <*> trCo env co
    R.AppTy f a
        | isTermApp f -> callTy env t
        | isTypeRetGhcKind (typeKind f) -> TApp <$> trTy env f <*> trTy env a
        | otherwise -> callTy env t
    R.CastTy inner co
        | not (isTypeRetGhcKind (typeKind inner))
        , coercionRole co == R.Nominal ->
            callTy env t
        | coercionRole co == R.Nominal
        , isTypeRetGhcKind (typeKind inner) ->
            TCast <$> trTy env inner <*> trKindCo env co
    _ -> failM ("unsupported type: " ++ pp t)
  where
    var v | Just (_, BUnitJoin _) <- bndOf v env = failM "unboxed-unit join in a type"
    var v | Just (i, BPrimVar _) <- bndOf v env = pure (reflect (EApp (EVar (nat i)) (EMatch Matchable)))
    var v = case indexOf v env of
        Just i -> pure (TVar (nat i))
        Nothing -> failM ("free variable in a type: " ++ pp v)
    -- See Note [Global TermVarTy in types].
    termVar v
        | Just (_, BUnitJoin _) <- bndOf v env = failM "unboxed-unit join in a type"
        | Just (i, BPrimVar _) <- bndOf v env = pure (reflect (EApp (EVar (nat i)) (EMatch Matchable)))
        | Just i <- indexOf v env = pure (TVar (nat i))
        | isGlobalId v || isJust (bndOf v env) = reflect <$> tyIdRef env v
        | otherwise = failM ("free variable in a type: " ++ pp v)

{- Note [Global TermVarTy in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Core Lint permits a closed global function or value identifier in
'R.TermVarTy' (@isNativeNamedOpaqueFunctionId@ / @isNativeNamedOpaqueValueId@).
When the identifier is already bound in @env@ (including @--dep@ upstream
bindings, local transparent rows, and local verified opaque bindings), 'indexOf'
gives its 'TVar' slot directly. When it is a pinned 'BDef'/'BUpDef' or an
unbound global 'Id', 'termVar' delegates to 'tyIdRef', which resolves
source-table definitions and enforces Note [Withheld bodies] by failing closed
on withheld, uninterpreted, or non-source-table globals.
-}

-- | The sides of a primitive nominal equality predicate ('getEqPredTys_maybe').
eqSides :: R.Type -> Maybe (R.Type, R.Type)
eqSides t = case getEqPredTys_maybe t of
    Just (R.Nominal, l, r) -> Just (l, r)
    _ -> Nothing

{- | The function of a source-table family @T:f@. Prefer an exact
'sourceTableId_maybe' owner in local scope, then an exact imported owner in
'ExtEnv' (keyed by GHC 'Name', including its module), and only fall back to
matching the stripped 'OccName' in local scope for the same module.
-}
sourceFun :: [Bnd] -> TyCon -> M (Maybe Id)
sourceFun _ tc | not (isTypeFamilyTyCon tc) = pure Nothing
sourceFun env tc = do
    let tcNm = tyConName tc
        stripped = stripPrefix "T:" (getOccString tcNm)
        exactVar v = isId v && sourceTableId_maybe v == Just tc
        sameModOcc strippedStr v =
            isId v
                && not (isWithheldBodyId v)
                && isNothing (uninterpTableId_maybe v)
                && nameModule_maybe (idName v) == nameModule_maybe tcNm
                && getOccString v == strippedStr
        collect p = reverse (concatMap (cand p) env)
        cand p (BVar v) = [v | p v]
        cand p (BCaseDef v _) = [v | p v]
        cand _ (BPrimVar _) = []
        cand _ (BUnitJoin _) = []
        cand p (BDef v _ _) = [v | p v]
        cand p (BUpDef v _ _) = [v | p v]
        cand _ BUpSlot{} = []
        cand p (BDefGroup v _ _ _ _ _) = [v | p v]
        cand p (BGroup _ members) = [v | (v, _) <- members, p v]
        cand _ (BRefinement _ _) = []
        cand _ BAnon = []
        cand _ (BPackage _) = []
        cand _ BSharedEq{} = []
        cand _ BSharedUnfold{} = []
        cand _ BSharedApplied{} = []
        cand _ BTransparent{} = []
    case collect exactVar of
        v : _ -> pure (Just v)
        [] -> do
            localTc <- M (\s -> Right (Map.lookup tcNm (stLocalSourceTcs s), s))
            case localTc of
                Just v -> pure (Just v)
                Nothing -> do
                    ext <- M (\s -> Right (stExt s, s))
                    case Map.lookup tcNm (extSourceTcs ext) of
                        Just v -> pure (Just v)
                        Nothing -> case stripped of
                            Nothing -> pure Nothing
                            Just strippedStr -> case collect (sameModOcc strippedStr) of
                                v : _ -> pure (Just v)
                                [] -> do
                                    localDefs <- M (\s -> Right (stLocalDefs s, s))
                                    case [v | (v, _, _) <- Map.elems localDefs, sameModOcc strippedStr v] of
                                        v : _ -> pure (Just v)
                                        [] -> pure Nothing

-- | Whether a type is a call 'R.TermAppTy', with more arguments by 'R.AppTy'.
isTermApp :: R.Type -> Bool
isTermApp R.TermAppTy{} = True
isTermApp R.ClassAppTy{} = True
isTermApp (R.AppTy f _) = isTermApp f
isTermApp _ = False

{- | A call in a type: 'TTm' of the call. A call without arguments is the
variable itself, the canonical form of 'reflect'.
-}
callTy :: [Bnd] -> R.Type -> M Ty
callTy env t = reflect <$> tyExpr env t

{- Note [Type-level lambdas]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The compiler lowers a type lambda to a scoped closed family
@$lambda:<owner>:<i>@ ('build_beta_lambda' in "GHC.Tc.Gen.HsType"). The
family has one binder for each captured variable, then one binder for each
binder of the lambda. It has one nominal equation, and the left side of that
equation is every binder as a distinct variable. Every arrow of the family
kind is unmatchable. An occurrence of the lambda applies the family to the
captured arguments only.

A type-level @case@ gives a scoped family too ('build_case_lambda' and
'compileOrderedSynthCase'). A case lambda is a @$lambda:@ family, and a case
on another scrutinee or in a signature is a @$case:@ family. Each equation
matches one column, the scrutinee, with a constructor applied to distinct
variables. Every other column is a distinct variable. A wildcard row, a
variable row or a nested pattern gives a decision tree: each node is a
@$case-node:@ family of the same form, and the right side of a node is a
leaf or a child node applied to variables. The binders of a node are named,
but no later kind mentions them. 'Fam.lambdaFamily' recognizes all these
families and gives their shape. It reads the equations from the declaration
with the same name in the compiler environment. A type in the Core of a
binding can refer to an earlier copy of a case family, whose equations are
the source rows of the case. The casts use the axioms of the decision tree.
The lookup by name cannot make the kernel accept a wrong equation. The kernel
checks each head and each reduction step, so a wrong declaration gives only a
rejection.

The kernel has no type-level lambda. Its families are saturated and return
'KType'. But a lambda with an index codomain is a term, and the importer
already gives a kind such as @Nat %Unmatchable -> Nat@ the form
@KTy (TArr ..)@ ('trKind''). So the importer translates the family to a
term lambda @L@, closed over the captures:

  * 'lambdaHead' gives one 'ELam' for each binder of an index kind and one
    'ETLam' for each binder of a 'Type'-returning kind, then the right side
    of the equation as a term. It translates the right side in the
    environment of the use site, because the right side names functions
    such as @plus@ through that environment. A named binder of an index
    kind that no later kind mentions is also an 'ELam'. The same walk gives
    the kernel type of @L@: 'TArr' for each 'ELam' and 'TAll' for each
    'ETLam'.
  * A named binder of an index kind that a later kind mentions is an
    'ETLam' over its 'KTy' kind, with 'TAll' in the type of @L@. 'trTy''
    encodes a @forall@ over an index kind in the same way. In later kinds
    the binder is a 'TVar', and in the right side a term use is an 'EVar'.
    An occurrence applies @L@ to the argument with 'ETApp'. Examples: the
    inferred matchability @t@ in @forall {t :: Matchability}. (Nat %t ->
    Nat) -> Nat -> Nat@, the kind of a lambda that captures an erased
    @f :: Nat -> Nat@; and @n@ in @forall (n :: Nat) -> Fin n -> Nat ->
    Nat@, the kind of a lambda that captures @i :: Fin n@.
  * The body of a case family is 'ECase' on the scrutinee binder, with one
    alternative for each constructor of its datatype, in order
    ('lambdaCase'). An alternative uses the first equation for its
    constructor; a later equation for the same constructor is dead. The
    alternative binds the fields as 'defaultAlt' does, with the variables
    of the equation. A child node in a right side is an occurrence, so it
    becomes its own head.
  * An occurrence @F t1 .. tj@, for any @j@ up to the arity, is the
    reflected application of @L@ to the translated arguments ('lambdaApp').
  * Each equation is a reduction. 'trReducingAxiom' joins @L t1 .. tk@ and
    the right side by 'SAppL', 'SBeta' and 'SCase' steps ('CoStep'). The
    index of the equation does not matter.
  * A congruence on the arguments is 'CoCall' with the head @L@.
  * The declaration walkers ('declTypesFor' and the two @declTypes@) visit
    the right sides and the kinds of the variables of every equation
    ('lambdaDeclTypes'). So a function
    in the body of a lambda in a datatype field becomes a slot of the
    datatype declaration.
  * @ScopedLambdaClosure@ relates two families with alpha-equal bodies. With
    the same captures, their heads translate to the same term, so
    'trReducingAxiom' gives 'CoRefl'.

The importer does not reduce @L t1 .. tk@ when it translates a type, because
kernel substitution does not reduce. Example: a variable @f@ of an arrow kind
in @P (f Z)@, instantiated at @L@, gives @P (L Z)@. The compiler writes the
same type as @P (F Z)@, and it supplies no coercion to a reduct.

The kernel checks the result as any other term in a type ('KTm', 'TyLam',
'TyTLam', 'TyCase'). Soundness does not depend on 'Fam.lambdaFamily'. These
forms stay outside the subset:

  * a 'Type' codomain, which has no term form;
  * a case without an equation for some constructor, because 'ECase' needs
    every alternative;
  * a case on a binder of kind 'Type'. A kind such as @Type -> Nat@ has no
    kernel form, and the compiler classifies the type with a node of kind
    @Type -> Bool@;
  * a case on a binder whose kind is not a datatype of the kernel;
  * a case on a constructor with slots other than fields;
  * @ScopedLambdaEta@, because the kernel has no eta rule;
  * a decomposition of a lambda application ('CAppL' needs a matchable head).
-}

{- | The shape of a lowered type lambda or case, or 'Nothing' for any other
type constructor. The shape comes from the declaration in the compiler
environment ('Fam.lambdaBranches').
-}
lambdaFamily :: TyCon -> Maybe (M Fam.LambdaFamily)
lambdaFamily tc
    | Fam.isLambdaFamily tc = Just $ do
        families <- M (\st -> Right (stFamily st, st))
        case Fam.lambdaFamily families tc of
            Just (Right lf) -> pure lf
            Just (Left why) -> failM (why ++ ": " ++ pp tc)
            Nothing -> failM ("type lambda family with another declaration: " ++ pp tc)
    | otherwise = Nothing

{- | The head of a type lambda and its kernel type. The walk over the binders
of the family builds both. The term binds every binder. The type binds only
the binders of 'TAll', because 'TArr' binds no variable in 'Ty'. See
Note [Type-level lambdas].
-}
lambdaHead :: [Bnd] -> TyCon -> Fam.LambdaFamily -> M (Expr, Ty)
lambdaHead env tc lf = go env env (tyConKind tc) [v | Bndr v _ <- tyConBinders tc]
  where
    go envE envT k vs
        | Just k' <- coreView k = go envE envT k' vs
    go envE envT k [] = do
        when (isTypeRetGhcKind k) $ failM ("type lambda with a Type codomain: " ++ pp tc)
        body <- case lf of
            Fam.LambdaBody vs rhs -> tyExpr (reverse (map BVar vs) ++ env) rhs
            Fam.LambdaCase col eqns -> lambdaCase env envE tc col eqns k
        (,) body <$> trTy envT k
    go envE envT (R.FunTy af m mult _ res) (v : vs)
        | af == R.FTF_T_T || af == R.FTF_Logical = do
            unless (isManyTy mult) $ failM ("linear type lambda arrow: " ++ pp tc)
            indexBinder (trTermMode (Var.funTyTermMode af)) m envE envT v res vs
    go envE envT (R.ForAllTy m (Bndr _ fl) res) (v : vs)
        | not (isCoVar v) = do
            let tm = trTermMode (Var.forAllTermMode fl)
            dom <- trKind envE (tyVarKind v)
            case dom of
                KTy _ | not (v `elemVarSet` tyCoVarsOfType res) -> indexBinder tm m envE envT v res vs
                KUnboxed _ -> failM ("type lambda binder of an unlifted kind: " ++ pp tc)
                _ -> do
                    flag <- unmatchable envE m
                    domT <- trKind envT (tyVarKind v)
                    (e, t) <- go (BVar v : envE) (BVar v : envT) res vs
                    pure (ETLam tm dom e, TAll tm flag domT t)
    go _ _ _ _ = failM ("unsupported type lambda kind: " ++ pp tc)
    -- A binder of an index kind that no later kind mentions: 'ELam' and 'TArr'.
    indexBinder tm m envE envT v res vs = do
        flag <- unmatchable envE m
        dom <- trKind envE (tyVarKind v)
        a <- case dom of
            KTy a -> pure a
            _ -> failM ("type lambda binder of a non-index kind: " ++ pp tc)
        aT <- trLiftedTy envT (tyVarKind v)
        mult <- trMultTy envT manyDataConTy
        (e, t) <- go (BVar v : envE) envT res vs
        pure (ELam tm TMultMany a e, TArr tm flag mult aT t)
    unmatchable env' m = do
        flag <- trMatchFlag env' m
        unless (flag == unmatchableTy) $ failM ("matchable type lambda arrow: " ++ pp tc)
        pure flag

-- | A type lambda applied to some of its arguments. See Note [Type-level lambdas].
lambdaApp :: [Bnd] -> TyCon -> Fam.LambdaFamily -> [R.Type] -> M Expr
lambdaApp env tc lf args = do
    (l, lTy) <- lambdaHead env tc lf
    applyCallArgsKernelTy env lTy l args

{- | The body of a type lambda that matches on the binder at column @col@. It
has one alternative for each constructor of the datatype, in order, from the
first equation for that constructor. @env@ is the environment of the use
site, and @envE@ binds the binders of the family. See Note [Type-level
lambdas].
-}
lambdaCase :: [Bnd] -> [Bnd] -> TyCon -> Int -> [([Var], DataCon, [Var], R.Type)] -> R.Type -> M Expr
lambdaCase env envE tc col eqns resK = do
    let binders = [v | Bndr v _ <- tyConBinders tc]
    (dtc, dargs) <- case splitTyConApp_maybe (tyVarKind (binders !! col)) of
        Just r -> pure r
        Nothing -> failM ("type lambda case on a binder that is not a datatype: " ++ pp tc)
    supportedAlgTyCon dtc
    let mask = maskOf dtc dargs
    mapM_ (requireSourceFields mask) (tyConDataCons dtc)
    (d, declSlots) <- tyConInfoMasked dtc mask
    decl <- M (\s -> Right (Map.lookup d (stDecls s), s))
    cons <- case decl of
        Just (MkDecl _ cs) -> pure cs
        _ -> failM ("type lambda case on a datatype without constructors: " ++ pp dtc)
    r <- trTy envE resK
    slotArgs <- mapM (slotArgIn envE) declSlots
    ts <- (slotArgs ++) <$> mapM (trTy envE) (unmasked mask dargs)
    let argEnv = Syn.tyArgs (revTys ts)
    alts <- forM (zip (tyConDataCons dtc) cons) $ \(dc, MkCon slots) ->
        case [(vs, fs, rhs) | (vs, dc', fs, rhs) <- eqns, dc' == dc] of
            (vs, fs, rhs) : _ -> do
                unless (length fs == length slots && all isFieldSlot slots) $
                    failM ("type lambda case on a constructor with slots other than fields: " ++ pp dc)
                let (pre, post) = splitAt col vs
                    envEq = reverse (map BVar pre ++ [BAnon] ++ map BVar post) ++ env
                    ty = galtTy slots (slotFieldPis TMultMany slots argEnv) argEnv r
                defaultAltWith (map BVar fs) envEq dc slots ty (\env' -> tyExpr env' rhs)
            [] -> failM ("non-exhaustive type lambda case: no equation for " ++ pp dc ++ " in " ++ pp tc)
    pure (ECase TMultMany (EVar (nat (length binders - 1 - col))) r alts)
  where
    isFieldSlot SField{} = True
    isFieldSlot _ = False

{- | The types in the equations of a type lambda or case: the right sides and
the kinds of the variables. The declaration walkers visit them as they visit
the equations of a family. See Note [Type-level lambdas].
-}
lambdaDeclTypes :: Fam.FamilyEnv -> TyCon -> [R.Type]
lambdaDeclTypes families tc =
    concat [coAxBranchRHS b : map tyVarKind (coAxBranchTyVars b) | b <- fromMaybe [] (Fam.lambdaBranches families tc)]

-- | Apply type-level call arguments according to the function's GHC type ('ETApp' for @forall@, 'EApp' for value arguments).
applyCallArgs :: [Bnd] -> R.Type -> Expr -> [R.Type] -> M Expr
applyCallArgs _ _ acc [] = pure acc
applyCallArgs env fTy acc (arg : rest)
    | Just fTy' <- coreView fTy = applyCallArgs env fTy' acc (arg : rest)
    | R.ForAllTy _ (Bndr tv _) body <- fTy = do
        t' <- trTy env arg
        let body' = TySubst.substTy (TySubst.extendTvSubst TySubst.emptySubst tv arg) body
        applyCallArgs env body' (ETApp acc t') rest
    | R.DepFunTy _ _ body <- fTy = do
        e' <- tyExpr env arg
        applyCallArgs env body (EApp acc e') rest
    | R.FunTy af _ _ a body <- fTy
    , isKernelArrFlag af a = do
        e' <- tyExpr env arg
        applyCallArgs env body (EApp acc e') rest
    | otherwise = failM ("unexpected function type in type-level call: " ++ pp fTy)

{- Note [Lexical class selector indices]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A scoped selector application names its dictionary. Recompute the method
domain and result from its instantiated type. Resolve the dictionary
against its actual binder and apply the class arguments, dictionary and
method arguments in their Core order. The index retains this head. Only
the wired operand congruence can supply equality between its arguments.
-}

-- | Check a lexical dictionary and recover the partially applied method.
scopedSelector :: [Bnd] -> Id -> [R.Type] -> R.Type -> R.Type -> R.Type -> M Expr
scopedSelector env sel insts dictTy operand kind = do
    (classBinders, _, _, _) <- maybe (failM "invalid scoped class method") pure (Core.nativeClassSelectorBinders sel)
    (predicate, domain, result) <- maybe (failM "invalid scoped class method arguments") pure (Core.nativeClassSelectorTys sel insts)
    unless (typeKind operand `eqType` domain && kind `eqType` result) $ failM "wrong scoped class operand or result kind"
    dict <- case dictTy of
        R.TermVarTy v | isNativeClassDictionaryId v -> pure v
        _ -> failM "expected a scoped class dictionary variable"
    actual <- case bndOf dict env of
        Just (_, BVar v) -> pure v
        Just (_, BCaseDef v _) -> pure v
        Just (_, BDef v _ _) -> pure v
        Just (_, BUpDef v _ _) -> pure v
        Just (_, BDefGroup v _ _ _ _ _) -> pure v
        Just (_, BGroup _ members) | Just (v, _) <- find ((== dict) . fst) members -> pure v
        _ -> failM "free scoped class dictionary"
    unless (isNativeClassDictionaryId actual && varType actual `eqType` varType dict) $
        failM "wrong scoped class dictionary metadata"
    evidence <- case Core.projectUniqueClassDict predicate [actual] of
        Core.ScopedDirectDict d | d == actual -> pure (Core.Var d)
        Core.ScopedSuperclassDict d e | d == actual -> pure e
        _ -> failM "wrong or ambiguous scoped class dictionary"
    let (classArgs, methodArgs) = splitAt (length classBinders) insts
    trExpr env (Core.mkApps (Core.Var sel) (map Core.Type classArgs ++ [evidence] ++ map Core.Type methodArgs))

-- | A term in a type, as an expression: a variable, a call or a constructor tree.
tyExpr :: [Bnd] -> R.Type -> M Expr
tyExpr env t = inTypeContext (tyExpr' env t)

tyExpr' :: [Bnd] -> R.Type -> M Expr
tyExpr' env t
    | Just l <- literalIndex t = ELit <$> l
    | Just t' <- coreView t = tyExpr' env t'
tyExpr' env t = case t of
    R.TyConApp tc [] | Just f <- isPromotedDataCon_maybe tc >>= matchLiteral -> pure (EMatch f)
    R.TyConApp tc [] | Just dc <- isPromotedDataCon_maybe tc, dc == oneDataCon -> pure EMultOne
    R.TyConApp tc [] | Just dc <- isPromotedDataCon_maybe tc, dc == manyDataCon -> pure EMultMany
    R.TyConApp tc [p, q] | tc `hasKey` multMulTyConKey -> EMultMul <$> tyExpr env p <*> tyExpr env q
    R.TermVarTy x -> var x
    R.TyVarTy v -> var v
    R.CastTy inner co
        | not (isTypeRetGhcKind (typeKind inner))
        , coercionRole co == R.Nominal ->
            ECast <$> tyExpr env inner <*> trCo env co
    R.ClassAppTy sel insts dict arg kind -> EApp <$> scopedSelector env sel insts dict arg kind <*> tyExpr env arg
    R.TermAppTy f a -> EApp <$> var f <*> tyExpr env a
    R.AppTy f a
        | isTermApp f -> EApp <$> tyExpr env f <*> tyExpr env a
        | not (isTypeRetGhcKind (typeKind f)) -> do
            f' <- tyExpr env f
            applyCallArgs env (typeKind f) f' [a]
    R.TyConApp tc args -> do
        mf <- sourceFun env tc
        case mf of
            Just f -> do
                f' <- varRef env f
                applyCallArgs env (idType f) f' args
            Nothing
                | Just (i, upTy) <- lookupUpSlotTc env tc ->
                    applyCallArgsKernelTy env upTy (EVar (nat i)) args
                | Just getB <- lambdaFamily tc -> getB >>= \b -> lambdaApp env tc b args
                | Fam.promotedResultFamily tc args -> do
                    (use, _, _) <- trPromotedFamilyUse tc args
                    tyExpr env (Fam.useRhs use)
                | Fam.appliedPromotedResultFamily tc args -> do
                    use <- trAppliedPromotedFamilyUse tc args
                    tyExpr env (Fam.useRhs use)
            Nothing -> case isPromotedDataCon_maybe tc of
                Just dc | not (isVanillaDataCon dc) -> promotedGadt env tc dc args t
                Just dc
                    | isVanillaDataCon dc
                    , not (retainedTele dc) -> do
                        let dtc = dataConTyCon dc
                            ntvs = length (tyConTyVars dtc)
                            (paramArgs, fieldArgs) = splitAt ntvs args
                        supportedAlgTyCon dtc
                        unless (length paramArgs == ntvs && length fieldArgs == length (dataConOrigArgTys dc)) $
                            failM ("unsaturated promoted constructor in term: " ++ pp t)
                        let mask = maskOf dtc paramArgs
                        (d, declSlots) <- tyConInfoMasked dtc mask
                        slotArgs <- mapM (slotArgIn env) declSlots
                        ts' <- (slotArgs ++) <$> mapM (trTy env) (unmasked mask paramArgs)
                        es' <- mapM (tyExpr env) fieldArgs
                        slots <- trSlotsMasked declSlots mask dc
                        pure (ECon (nat d) (nat (dataConTag dc - 1)) ts' (slotOrder slots) [] [] es')
                _ -> failM ("unsupported term in a type: " ++ pp t)
    _ -> failM ("unsupported term in a type: " ++ pp t)
  where
    var v
        | isTyVar v = do
            k <- trKind env (tyVarKind v)
            case k of
                KTy _ -> varRef env v
                _ -> failM ("a non-term type variable in a call: " ++ pp v)
        | otherwise = tyIdRef env v

{- | Interpret a saturated promoted GADT constructor as its checked value.
The result kind supplies the parent parameters. The promoted telescope
supplies the existential arguments. The wrapper equations must be reflexive
at this instantiation. The kernel checks these equations and all field types.
-}
promotedGadt :: [Bnd] -> TyCon -> DataCon -> [R.Type] -> R.Type -> M Expr
promotedGadt env promoted dc args app = do
    let parent = dataConTyCon dc
        userVars = dataConUserTyVars dc
        (universals, existentials, _, theta, fields, _) = dataConFullSig dc
        (userArgs, fieldArgs) = splitAt (length userVars) args
        binders = [v | Bndr v _ <- tyConBinders promoted]
    supportedAlgTyCon parent
    unless
        ( null theta
            && not (retainedTele dc)
            && all isTyVar existentials
            && take (length userVars) binders == userVars
            && length binders == length userVars + length fields
        )
        $ failM ("unsupported promoted constructor telescope: " ++ pp dc)
    unless (length args == length binders) $
        failM ("unsaturated promoted constructor: " ++ pp app)
    case splitTyConApp_maybe (typeKind app) of
        Just (result, params) | result == parent && length params == length universals -> do
            let subst = TySubst.zipTvSubst userVars userArgs
                specialize = TySubst.substTy subst
                mask = maskOf parent params
            (d, declSlots) <- tyConInfoMasked parent mask
            slotArgs <- mapM (slotArgIn env) declSlots
            ts <- (slotArgs ++) <$> mapM (trTy env) (unmasked mask params)
            xs <- mapM (trTy env . specialize . R.TyVarTy) existentials
            es <- mapM (tyExpr env) fieldArgs
            slots <- trSlotsMasked declSlots mask dc
            evidence <- synthPromotedEqs dc (Syn.tyArgs (revTys ts)) xs es slots
            pure (ECon (nat d) (nat (dataConTag dc - 1)) ts (slotOrder slots) xs evidence es)
        _ -> failM ("promoted constructor result disagrees with its datatype: " ++ pp app)

-- | Synthesize reflexive or cast-bridged nominal equation proofs for a promoted GADT constructor.
synthPromotedEqs :: DataCon -> [Arg] -> [Ty] -> [Expr] -> [Slot] -> M [RArg]
synthPromotedEqs _ _ [] [] [] = pure []
synthPromotedEqs dc env (x : xs) es (SEx _ : ss) = synthPromotedEqs dc (ArgTy x : env) xs es ss
synthPromotedEqs dc env xs es (SEq (MkEqn l r) : ss) = do
    let expL = substParamsD Zero env l
        expR = substParamsD Zero env r
    ko <-
        if expL == expR
            then pure (CoRefl expL)
            else case bridgeCastTy expL expR of
                Just br -> pure br
                Nothing -> failM ("promoted constructor equation is not reflexive: " ++ pp dc)
    (RANom ko :) <$> synthPromotedEqs dc (ArgCo ko : env) xs es ss
synthPromotedEqs dc env xs (e : es) (SField _ _ : ss) =
    synthPromotedEqs dc (ArgTy (reflect e) : env) xs es ss
synthPromotedEqs dc env xs (_ : es) (SPrimField _ : ss) =
    synthPromotedEqs dc env xs es ss
synthPromotedEqs dc _ _ _ _ = failM ("unsupported promoted constructor telescope: " ++ pp dc)

{- | Translate a list of parameter variables in telescope order, checking each
kind in the reversed environment starting at @baseEnv@.
Returns the translated kinds in source order and the final reversed environment.
-}
trParamKindsIn :: [Bnd] -> TySubst.Subst -> [Var] -> M ([Kind], [Bnd])
trParamKindsIn baseEnv kSubst = go baseEnv
  where
    go env [] = pure ([], env)
    go env (v : vs) = do
        k <- trKind env (TySubst.substTy kSubst (tyVarKind v))
        (ks, env') <- go (BVar v : env) vs
        pure (k : ks, env')

{- | Translate a list of parameter variables in telescope order, checking each
kind in the reversed environment of earlier parameters.
Returns the translated kinds in source order and the final reversed environment.
-}
trParamKinds :: TySubst.Subst -> [Var] -> M ([Kind], [Bnd])
trParamKinds = trParamKindsIn []

{- Note [Coercion existentials in worker telescopes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In the fork, constructors with heterogeneous equality constraints carry
nominal coercion existentials in their worker telescope:

  * 'HEq#' (the constructor of '(~~)') binds a kind-equality coercion
    variable @ck :: k ~# l@ in 'dataConExTyCoVars' followed by the
    transported index equality @(a |> ck) ~# b@ in 'theta'.
  * 'HRefl' (the constructor of '(:~~:)') and user heterogeneous GADTs
    expose the worker's homogeneous kind-proof coercion variables through
    'dataConExTyCoVars' and the transported index equalities through
    'dataConGadtProof_maybe' (or 'dataConRetainedResultProofs' for retained
    telescopes).

Each existential coercion variable becomes an 'SEq' slot that binds its
variable in the slot environment, matching the kernel's telescope binding
semantics (Slice 9b-1, step 2). At worker and wrapper call sites, GHC can
simplify @(x |> <k>_N) ~# x@ to @<x>_N@, so 'bridgeCoEnds' and the
synthesized wrapper/promoted proofs bridge cast-proof endpoint differences
via 'bridgeCastTy' (using 'CoGRefl'). At -O0, GHC extracts 'HEq#' evidence
with nested single-constructor cases returning @Core.Coercion@; 'trCase'
floats the single-constructor case out and substitutes the coercion variable
before translating.

Kind-level equality @Type ~# Type@ (for example @Int :~~: Bool@) stays
outside the subset until Slice 9b item 3 adds 'KindCo'.
-}

{- | Translate a list of existential type or coercion variables in worker
telescope order under an initial reversed environment @env@. See Note
[Coercion existentials in worker telescopes].
-}
trExSlots :: DataCon -> TySubst.Subst -> [Bnd] -> [Var] -> M ([Slot], [Bnd])
trExSlots dc kSubst = go
  where
    go env [] = pure ([], env)
    go env (x : xs)
        | isCoVar x = do
            s <- trThetaSlot dc kSubst env (varType x)
            case s of
                SEq _ -> do
                    (ss, env') <- go (BVar x : env) xs
                    pure (s : ss, env')
                _ -> failM ("coercion existential without nominal equality: " ++ pp dc)
        | otherwise = do
            k <- trKind env (TySubst.substTy kSubst (tyVarKind x))
            (ss, env') <- go (BVar x : env) xs
            pure (SEx k : ss, env')

{- Note [Covering closed family equation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The last equation captures every input. Apply it to the first equation's
patterns and compare the typed RHS in that equation's scope. Both native
branches then translate to the single covering equation. The kernel uses
its usual ordered selection and reconstructs the RHS from that equation.

A linked signature can contain the pre-projection table or a table from
another version of the native declaration. Check the complete canonical
table before using a seeded family key. A cached one-rule catch-all also
needs this comparison when the current native table has ceased to qualify.
-}

{- Note [Seeded family tables]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The family key records the classifier. Check the rules in the live
declaration before using a seeded family table under this key.

Install the slot memo before the comparison. A recursive family RHS
can then refer to the current declaration while building the live table.
A failed comparison discards changes to the importer state.
-}

-- | Check a seeded declaration against the live specialized telescope.
checkCachedDeclaration :: TyCon -> [Maybe R.Type] -> [DeclSlot] -> Decl -> M ()
checkCachedDeclaration tc mask slots cached
    | isFixedRecordMask tc mask = do
        live <- trDeclMasked tc mask slots
        unless (live == cached) $
            failM ("upstream .ohs fixed record telescope disagrees with live GHC: " ++ pp tc)
    | otherwise = checkCachedFamily tc mask slots cached

-- | Compare a seeded family to its live declaration. See Note [Seeded family tables].
checkCachedFamily :: TyCon -> [Maybe R.Type] -> [DeclSlot] -> Decl -> M ()
checkCachedFamily tc mask slots cached =
    when (isTypeFamilyTyCon tc || cachedIsFamily) $ do
        live <- trDeclMasked tc mask slots
        unless (live == cached) $
            failM ("upstream .ohs " ++ familyClass ++ " family table disagrees with live GHC: " ++ pp tc)
  where
    cachedIsFamily = case cached of
        MkFamilyDecl{} -> True
        _ -> False
    familyClass = case (famTyConFlav_maybe tc, cached) of
        (Just (ClosedTypeFamilyTyCon _), _) -> "closed"
        (_, MkFamilyDecl _ ClosedEquations _) -> "closed"
        (Just OpenTypeFamilyTyCon, _) | hasDatatypeClassifier mask -> "specialized open"
        _ -> "open"

{- | Translate the declaration of a datatype, newtype, boxed equality, or type
family with the given @Type@-instantiation mask and leading Form A value slots.
Parameters are in standard de Bruijn telescope order (later parameters at
smaller indices, most recent at 0). See Note [Form A declarations over slots]
and Note [Form A family slot ordering].
-}
trDeclMasked :: TyCon -> [Maybe R.Type] -> [DeclSlot] -> M Decl
trDeclMasked tc mask declSlots
    | isTypeFamilyTyCon tc = do
        families <- M (\st -> Right (stFamily st, st))
        decl <- either failM pure (Fam.lookupFamily families tc)
        let tvs = tyConTyVars tc
            mode = case Fam.familyFlavour decl of Fam.OpenFamily -> OpenEquations; Fam.ClosedFamily -> ClosedEquations
        unless (isLiftedTypeKind (TySubst.substTy (maskSubst mask tvs) (tyConResKind tc))) (failM "family result requires a lifted representation")
        (slotKs, slotEnv) <- trDeclSlotKinds declSlots
        -- See Note [Form A family slot ordering].
        unless (and [isJust (I.elaborateK Zero depth k) | (depth, k) <- zip (iterate Succ Zero) slotKs]) $
            failM ("family slot kind is outside its preceding slots: " ++ pp tc)
        (valKs, _) <- trParamKindsIn slotEnv (maskSubst mask tvs) (unmasked mask tvs)
        allRules <- mapM (fmap snd . trFamilyRule declSlots slotKs mask . snd . snd) (Fam.specializedBranches mask decl)
        rules <- case Fam.closedCoveringBranch decl of
            Nothing -> pure allRules
            Just _ -> case allRules of
                [MkFamilyRule _ ps first, fallback@(MkFamilyRule _ covers rhs)]
                    | null declSlots && all isNothing mask && all (== Capture) covers
                    , substParams (revTys (patternArgs Zero ps)) rhs == first ->
                        pure [fallback]
                _ -> failM "closed family covering equation disagrees with the translated declaration"
        unless (consistentRules mode rules) (failM "family equations overlap after kind specialization")
        pure (MkFamilyDecl (slotKs ++ valKs) mode rules)
    | isBoxedEqTyCon tc = case mask of
        [Nothing, Nothing, Nothing] ->
            pure (MkDecl [KType, KTy (TVar 0), KTy (TVar 1)] [MkCon [SEq (MkEqn (TVar 1) (TVar 0))]])
        [Just kGhc, Nothing, Nothing] -> do
            k <- trKind [] kGhc
            pure (MkDecl [k, shiftKind 0 k] [MkCon [SEq (MkEqn (TVar 1) (TVar 0))]])
        _ -> failM ("boxed equality with unexpected Type instantiation: " ++ pp tc)
    | otherwise = do
        supportedTyCon tc
        let tvs = tyConTyVars tc
            kSubst = maskSubst mask tvs
            valTvs = unmasked mask tvs
        unless (isLiftedTypeKind (TySubst.substTy kSubst (tyConResKind tc))) $
            failM ("datatype result requires a lifted representation: " ++ pp tc)
        (slotKs, slotEnv) <- trDeclSlotKinds declSlots
        (valKs, paramEnv) <- trParamKindsIn slotEnv kSubst valTvs
        if isNewTyCon tc
            then do
                let allTys = [maybe (R.TyVarTy v) id m | (m, v) <- zip mask tvs]
                    repTy = newTyConInstRhs tc allTys
                rep <- trLiftedTy paramEnv repTy
                pure (MkNewDecl (slotKs ++ valKs) rep)
            else do
                cons <- forM (tyConDataCons tc) (trConMasked declSlots mask)
                pure $
                    if isCoinductiveTyCon tc
                        then MkCoDecl (slotKs ++ valKs) cons
                        else MkDecl (slotKs ++ valKs) cons

{- | Translate a constructor with the given Form A slots and kind-instantiation
mask to its telescope (Note [Constructor telescopes] in "DHCore.Dep.Sig").
-}
trConMasked :: [DeclSlot] -> [Maybe R.Type] -> DataCon -> M Con
trConMasked declSlots mask dc = do
    layout <- checkedScalarLayout mask dc
    MkCon <$> trWorkerSlotsMasked declSlots mask dc layout

-- | Store a concrete primitive field strictly. All other fields must be lifted.
trValueSlot :: [Bnd] -> R.Type -> R.Type -> M Slot
trValueSlot env mult t
    | isLiftedTypeKind (typeKind t) = SField <$> trMultTy env mult <*> trLiftedTy env t
    | otherwise =
        trTy env t >>= \case
            TPrim p -> pure (SPrimField p)
            _ -> failM ("unsupported unlifted constructor field: " ++ pp t)

-- | Translate one constraint predicate of a constructor's @theta@ to an 'SEq' or dictionary 'SField' slot.
trThetaSlot :: DataCon -> TySubst.Subst -> [Bnd] -> R.Type -> M Slot
trThetaSlot dc kSubst env p0 = do
    let p = TySubst.substTy kSubst p0
    case Size.splitSizeOrdPredWithKind_maybe p of
        Just (rel, k, l, r) -> do
            s <- trSizeSort k
            SSizeOrd (trSizeOrdRel rel) s <$> trTy env l <*> trTy env r
        Nothing -> case getEqPredTys_maybe p of
            Just (R.Nominal, l, r) -> do
                _ <- trKind env (TySubst.substTy kSubst (typeKind l))
                _ <- trKind env (TySubst.substTy kSubst (typeKind r))
                l' <- trTy env l
                r' <- trTy env r
                pure (SEq (MkEqn l' r'))
            Just (R.Representational, l, r) -> do
                let lifted t = isLiftedTypeKind (TySubst.substTy kSubst (typeKind t))
                unless (lifted l && lifted r) $ failM ("representational constructor evidence requires lifted endpoints: " ++ pp p)
                SEqR <$> (MkEqn <$> trTy env l <*> trTy env r)
            Just _ -> failM ("unsupported equality role in constructor: " ++ pp dc)
            Nothing -> do
                ty <- trTy env p
                pure (SField TMultMany ty)

{- Note [One-to-one scalar worker fields]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An ordinary Core case binds the worker fields. Use a worker telescope
only when each changed source field has one observed primitive operand.
A boxed Int can unpack directly. A scalar newtype over Int must first
cast with its own representational axiom, in the source-to-Int direction.
The Int and Word pair unpacks each field in the wrapper's case order.

Keep the source telescope for promoted constructor syntax. The
worker layout supplies no nominal equality at the original index.
-}

-- | The boxed input to a supported primitive wrapper case.
data ScalarBox = BoxedInt | NewtypeInt !TyCon | BoxedWord

-- | The constructor and primitive sort of a checked scalar field.
scalarBoxInfo :: ScalarBox -> (DataCon, TyCon, PrimTy, LitNumType)
scalarBoxInfo BoxedWord = (wordDataCon, wordPrimTyCon, PWord, LitNumWord)
scalarBoxInfo _ = (intDataCon, intPrimTyCon, PInt, LitNumInt)

-- | The unpacked fields whose source types are lifted at this kind mask.
unpackedLiftedFields :: [Maybe R.Type] -> DataCon -> [Int]
unpackedLiftedFields mask dc =
    [ i
    | (i, (field, bang)) <- zip [0 ..] (zip (dataConOrigArgTys dc) (dataConImplBangs dc))
    , isUnpacked bang
    , liftedSourceField mask dc field
    ]

-- | Check a source field after instantiation of its kind parameters.
liftedSourceField :: [Maybe R.Type] -> DataCon -> R.Scaled R.Type -> Bool
liftedSourceField mask dc =
    isLiftedTypeKind . typeKind . TySubst.substTy (maskSubst mask (dataConUnivTyVars dc)) . R.scaledThing

-- | Require the direct forward coercion of a nullary newtype over Int.
intUnpackNewtype :: R.Type -> R.Coercion -> Maybe TyCon
intUnpackNewtype source co@(R.AxiomCo (UnbranchedAxiom ax) []) = do
    (tc, []) <- splitTyConApp_maybe source
    guard (null (tyConTyVars tc) && co_ax_tc ax == tc && newTyConCo_maybe tc == Just ax)
    let Pair from to = coercionKind co
    guard (coercionRole co == R.Representational && from `eqType` source && to `eqType` intTy)
    guard (newTyConInstRhs tc [] `eqType` intTy)
    pure tc
intUnpackNewtype _ _ = Nothing

-- | Validate the source and worker slots in their original order.
checkedScalarLayout :: [Maybe R.Type] -> DataCon -> M [(Int, ScalarBox)]
checkedScalarLayout mask dc = case unpackedLiftedFields mask dc of
    [] -> pure []
    positions
        | isVanillaDataCon dc
        , not (retainedTele dc)
        , dataConUserTyVars dc == dataConUnivTyVars dc
        , elemIndex dc (tyConDataCons (dataConTyCon dc)) == Just (dataConTag dc - 1)
        , length original == dataConSourceArity dc
        , length worker == dataConRepArity dc
        , length original == length worker
        , length bangs == length original
        , dataConRepFieldCounts dc == replicate (length original) 1
        , Just fields <- sequence (zipWith3 (fieldMatches positions) [0 ..] (zip original bangs) worker)
        , let layout = [entry | Just entry <- fields]
        , supported layout ->
            pure layout
    _ -> failM ("unsupported unpacked lifted constructor layout: " ++ pp dc)
  where
    original = dataConOrigArgTys dc
    worker = dataConRepArgTys dc
    bangs = dataConImplBangs dc
    supported [(_, BoxedInt)] = True
    supported [(_, NewtypeInt _)] = True
    supported [(0, BoxedInt), (1, BoxedWord)] = length original == 2
    supported _ = False
    fieldMatches positions i (source, bang) rep = do
        guard (R.scaledMult source `eqType` R.scaledMult rep)
        let src = R.scaledThing source
            dst = R.scaledThing rep
        if i `elem` positions
            then do
                box <- case bang of
                    HsUnpack Nothing | src `eqType` intTy -> Just BoxedInt
                    HsUnpack Nothing | src `eqType` wordTy -> Just BoxedWord
                    HsUnpack (Just co) -> NewtypeInt <$> intUnpackNewtype src co
                    _ -> Nothing
                let (_, primitive, _, _) = scalarBoxInfo box
                guard (dst `eqType` R.TyConApp primitive [])
                pure (Just (i, box))
            else do
                guard (isLiftedTypeKind (typeKind src) && src `eqType` dst)
                pure Nothing

-- | A linked declaration must agree with the live constructor representation.
checkCachedWorkerLayout :: TyCon -> [Maybe R.Type] -> Decl -> M ()
checkCachedWorkerLayout tc mask decl = do
    let dcs = tyConDataCons tc
        cached = case decl of
            MkDecl _ cs -> cs
            MkCoDecl _ cs -> cs
            _ -> []
        mismatch = failM ("upstream .ohs constructor worker layout disagrees with live GHC: " ++ pp tc)
        slotMatches layout (i, slot) = case (lookup i layout, slot) of
            (Just box, SPrimField p) -> let (_, _, expected, _) = scalarBoxInfo box in p == expected
            (Nothing, SField _ _) -> True
            _ -> False
        boxedAsPrim dc field slot = case slot of
            SPrimField _ -> liftedSourceField mask dc field
            _ -> False
    layouts <- mapM (checkedScalarLayout mask) dcs
    when (any (not . null) layouts && length dcs /= length cached) mismatch
    forM_ (zip3 dcs layouts cached) $ \(dc, layout, MkCon slots) -> case layout of
        [] ->
            when
                ( isVanillaDataCon dc
                    && not (retainedTele dc)
                    && or (zipWith (boxedAsPrim dc) (dataConOrigArgTys dc) slots)
                )
                mismatch
        _ ->
            unless (length slots == dataConRepArity dc && all (slotMatches layout) (zip [0 ..] slots)) mismatch

-- | Require the old source telescope at a type-level constructor use.
requireSourceFields :: [Maybe R.Type] -> DataCon -> M ()
requireSourceFields mask dc =
    unless (null (unpackedLiftedFields mask dc)) $
        failM ("unpacked lifted constructor field requires a worker representation: " ++ pp dc)

-- | Read constructor fields as written in their source type.
trSlotsMasked :: [DeclSlot] -> [Maybe R.Type] -> DataCon -> M [Slot]
trSlotsMasked declSlots mask dc = do
    requireSourceFields mask dc
    trSlotsFromFields declSlots mask dc (dataConOrigArgTys dc)

-- | Read ordinary constructor fields from their checked runtime layout.
trWorkerSlotsMasked :: [DeclSlot] -> [Maybe R.Type] -> DataCon -> [(Int, ScalarBox)] -> M [Slot]
trWorkerSlotsMasked declSlots mask dc layout =
    trSlotsFromFields declSlots mask dc (if null layout then dataConOrigArgTys dc else dataConRepArgTys dc)

-- | Translate telescope slots in their binder order.
trSlotsFromFields :: [DeclSlot] -> [Maybe R.Type] -> DataCon -> [R.Scaled R.Type] -> M [Slot]
trSlotsFromFields declSlots mask dc args = do
    let (univ, _, eqSpec, theta, _, _) = dataConFullSig dc
        workerExs = dataConExTyCoVars dc
        subst = maskSubst mask univ
        univValTvs = unmasked mask univ
        slotEnv = reverse (map declSlotBnd declSlots)
        paramEnv = reverse (map BVar univValTvs) ++ slotEnv
        tc = dataConTyCon dc
    kSubst <- case mask of
        [Just a, Just p]
            | Just (family, actuals) <- retainedSigmaMask tc a p -> do
                families <- M (\st -> Right (stFamily st, st))
                canon <- either failM pure (Fam.retainedSigmaCon families tc)
                (formals, slotArgs) <- fmap unzip $ forM declSlots $ \case
                    DeclSlotType v actual -> pure (R.TyVarTy v, actual)
                    _ -> failM "retained Sigma needs lexical parameters"
                unless (eqTypes actuals slotArgs) $
                    failM "retained Sigma parameters differ from its codomain application"
                (params, domain) <- retainedSigmaTelescope family actuals a
                unless (eqTypes formals (map R.TyVarTy params)) $
                    failM "retained Sigma slots disagree with the canonical codomain binders"
                let schematic = mkTyConApp family formals
                    sigmaSubst = maskSubst [Just domain, Just schematic] univ
                case dataConRepArgBinders dc of
                    [Just witness, Nothing]
                        | dc == canon ->
                            -- Resolve the occurrence in p x to the same binder at the fixed domain.
                            let witness' = setIdType witness (TySubst.substTy sigmaSubst (idType witness))
                             in pure (TySubst.extendSubstInScope sigmaSubst witness')
                    _ -> failM "retained Sigma slots do not refer to Pair's witness"
        _ -> pure subst
    if retainedTele dc
        then do
            when (not (null theta) && dataConHasTrailingContext dc) $
                failM ("retained constructor with trailing constraint: " ++ pp dc)
            trTeleSlotsMasked dc kSubst paramEnv workerExs eqSpec theta args
        else do
            (exSlots, env0) <- trExSlots dc kSubst paramEnv workerExs
            (eqSlots, env1) <- case dataConGadtProof_maybe dc of
                Just (_, proofFields) -> foldProofFields dc kSubst env0 proofFields
                Nothing -> do
                    (eqs, env') <- foldEqSpecs dc kSubst env0 eqSpec
                    pure (map SEq eqs, env')
            (thetaSlots, env2) <- foldTheta dc kSubst env1 theta
            fs <- foldFields kSubst env2 args
            pure (exSlots ++ eqSlots ++ thetaSlots ++ fs)
  where
    foldEqSpecs _ _ env [] = pure ([], env)
    foldEqSpecs d ks env (eq : rest) = do
        e <- trEqSpecMasked d ks env eq
        (es, env') <- foldEqSpecs d ks (BAnon : env) rest
        pure (e : es, env')
    foldProofFields _ _ env [] = pure ([], env)
    foldProofFields d ks env (p : rest) = do
        s <- trThetaSlot d ks env p
        case s of
            SEq _ -> do
                (ss, env') <- foldProofFields d ks (BAnon : env) rest
                pure (s : ss, env')
            _ -> failM ("transported GADT proof without nominal equality: " ++ pp d)
    foldTheta _ _ env [] = pure ([], env)
    foldTheta d ks env (p : rest) = do
        s <- trThetaSlot d ks env p
        let env' = case s of
                SEq _ -> BAnon : env
                SField _ _ -> BAnon : env
                _ -> env
        (ss, env'') <- foldTheta d ks env' rest
        pure (s : ss, env'')
    foldFields _ _ [] = pure []
    foldFields ks env (a : rest) = do
        s <- trValueSlot env (TySubst.substTy ks (R.scaledMult a)) (TySubst.substTy ks (R.scaledThing a))
        let env' = case s of
                SField _ _ -> BAnon : env
                _ -> env
        (s :) <$> foldFields ks env' rest

-- | Whether a constructor has retained fields or telescope binders.
retainedTele :: DataCon -> Bool
retainedTele dc = not (null (dataConTeleBndrs dc)) || any (/= Nothing) (dataConRepArgBinders dc)

-- | One result equation of a constructor under kind substitution @kSubst@.
trEqSpecMasked :: DataCon -> TySubst.Subst -> [Bnd] -> EqSpec -> M Eqn
trEqSpecMasked dc kSubst env eq = do
    let lhsGhc = TySubst.substTy kSubst (R.TyVarTy (eqSpecTyVar eq))
        rhsGhc = TySubst.substTy kSubst (eqSpecType eq)
    _ <- trKind env (TySubst.substTy kSubst (tyVarKind (eqSpecTyVar eq)))
    _ <- trKind env (TySubst.substTy kSubst (typeKind rhsGhc))
    l <- trTy env lhsGhc
    r <- trTy env rhsGhc
    pure (MkEqn l r)

{- | The slots of a retained constructor under kind substitution @kSubst@.
The scope of a slot type is the reversed environment of the unmasked
parameters, the existentials, the nominal equality constraints, and the
retained fields before it.
-}
trTeleSlotsMasked :: DataCon -> TySubst.Subst -> [Bnd] -> [Var] -> [EqSpec] -> [R.Type] -> [R.Scaled R.Type] -> M [Slot]
trTeleSlotsMasked dc kSubst paramEnv exs eqSpec theta args = do
    let rbs = dataConRepArgBinders dc
    unless (length rbs == length args) $ failM ("retained field binders do not match the fields: " ++ pp dc)
    (leadEx, env0) <- trExSlots dc kSubst paramEnv exs
    (thetaSlots, env1) <- foldTheta env0 theta
    rest <- go env1 0 (zip rbs args) (dataConTeleBndrs dc)
    pure (leadEx ++ thetaSlots ++ rest)
  where
    foldTheta env [] = pure ([], env)
    foldTheta env (p : rest) = do
        s <- trThetaSlot dc kSubst env p
        let env' = case s of
                SEq _ -> BAnon : env
                SField _ _ -> BAnon : env
                _ -> env
        (ss, env'') <- foldTheta env' rest
        pure (s : ss, env'')
    foldEqSpecs _ [] = pure []
    foldEqSpecs env (eq : rest) = do
        e <- trEqSpecMasked dc kSubst env eq
        es <- foldEqSpecs (BAnon : env) rest
        pure (SEq e : es)
    go env i fields tele = do
        (eslots, env1, tele') <- teleAt env i tele
        case fields of
            [] -> case dataConRetainedResultProofs dc of
                [] -> (eslots ++) <$> foldEqSpecs env1 eqSpec
                resProofs -> (eslots ++) . fst <$> trExSlots dc kSubst env1 resProofs
            (mb, a) : rest -> do
                let ghcMult = TySubst.substTy kSubst (R.scaledMult a)
                    ghcTy = TySubst.substTy kSubst (R.scaledThing a)
                (slot, env2) <- case mb of
                    Nothing -> do
                        f <- trValueSlot env1 ghcMult ghcTy
                        let env' = case f of
                                SField _ _ -> BAnon : env1
                                _ -> env1
                        pure (f, env')
                    Just b -> do
                        mp <- trMultTy env1 ghcMult
                        f <- trLiftedTy env1 ghcTy
                        pure (SField mp f, BVar b : env1)
                slots <- go env2 (i + 1) rest tele'
                pure (eslots ++ slot : slots)
    teleAt env i (b : bs)
        | ctb_after b <= i = do
            (s, env') <- teleSlot env b
            (ss, env'', bs') <- teleAt env' i bs
            pure (s : ss, env'', bs')
        | otherwise = pure ([], env, b : bs)
    teleAt env _ [] = pure ([], env, [])
    teleSlot env b
        | isTyVar (ctb_var b) = do
            k <- trKind env (TySubst.substTy kSubst (tyVarKind (ctb_var b)))
            pure (SEx k, BVar (ctb_var b) : env)
        | otherwise = do
            s <- trThetaSlot dc kSubst env (varType (ctb_var b))
            let env' = case s of
                    SEq _ -> BVar (ctb_var b) : env
                    SField _ _ -> BVar (ctb_var b) : env
                    _ -> env
            pure (s, env')

-- | Preserve the binder flag of a native existential.
trExistsFlag :: Var.ExistsTyFlag -> ExistsFlag
trExistsFlag Var.ExplicitExists = ExplicitExists
trExistsFlag Var.ImplicitExists = ImplicitExists

-- | Identify the two builtin existential rules at the requested role.
existsRuleFlag :: R.Role -> CoAxiomRule -> Maybe Var.ExistsTyFlag
existsRuleFlag role rule
    | rule == snd (existsCoRule Var.ExplicitExists role) = Just Var.ExplicitExists
    | rule == snd (existsCoRule Var.ImplicitExists role) = Just Var.ImplicitExists
    | otherwise = Nothing

-- | Recheck the stored roles and endpoints against the compiler's rule.
checkedBuiltin :: CoAxiomRule -> CoAxiomRule -> [R.Coercion] -> Bool
checkedBuiltin (BuiltInRule name role roles _) (BuiltInRule key resultRole premiseRoles proves) args =
    name == key
        && role == resultRole
        && roles == premiseRoles
        && map coercionRole args == premiseRoles
        && isJust (proves (map coercionKind args))
checkedBuiltin _ _ _ = False

-- | The scoped premise must quantify over an erased witness at both endpoints.
existsPremise :: R.Role -> Var.ExistsTyFlag -> CoAxiomRule -> [R.Coercion] -> M R.Coercion
existsPremise role flag rule args = case args of
    [scoped] | checkedBuiltin rule (snd (existsCoRule flag role)) args -> pure scoped
    _ -> failM "existential congruence without an unmatchable scoped forall premise"

-- | Check the retained coercion binder and both body endpoint kinds as in Core Lint.
checkRetBinder :: Id -> R.Coercion -> M ()
checkRetBinder b body = do
    let Pair left right = coercionKind body
    unless (isNativeOpaqueValueId b && typeKind left `eqType` liftedTypeKind && typeKind right `eqType` liftedTypeKind) $
        failM "retained coercion requires a lifted runtime binder and lifted result types"

{- | Check the nominal domain premise of a retained function coercion at either role.
GHC simplifies inverse casts after it transports the right endpoint under the binder.
-}
trRetDomain :: [Bnd] -> Var.DepFunTyFlag -> Id -> R.Coercion -> R.Coercion -> R.Coercion -> M (Co, Maybe Co)
trRetDomain env vr b d body co = do
    let Pair left right = coercionKind d
    unless (coercionRole d == R.Nominal && idType b `eqType` left && isNativeIndexDomainConversion left right) $
        failM ("retained function requires a nominal coercion from its domain: " ++ pp d)
    domain <- trCo env d
    a <- trLiftedTy env right
    let Pair _ bodyR = coercionKind body
        Pair _ target = coercionKind co
    rightBody <- trLiftedTy (BVar b : env) bodyR
    expected <- trTy env target
    mp <- trMultTy env (Var.idMult b)
    let argument = ECast (EVar Zero) (CoSym (shiftCo Zero domain))
        raw = mkRetFun ModeP (trRetVis vr) mp a (instTm (shiftTy (Succ Zero) rightBody) argument)
    if raw == expected
        then pure (domain, Nothing)
        else case bridgeCastTy raw expected of
            Just proof -> pure (domain, Just proof)
            Nothing -> failM ("unsupported simplification of retained function endpoint: " ++ pp co)

-- | Extract the left and right nominal endpoint coercions from a nominal equality-predicate coercion.
splitNomEqPredCo :: [Bnd] -> R.Coercion -> M (Co, Co)
splitNomEqPredCo env co = do
    unless (coercionRole co == R.Nominal) $
        failM ("non-nominal equality-predicate coercion: " ++ pp co)
    let Pair l r = coercionKind co
    case (eqSides l, eqSides r) of
        (Just (l1, l2), Just _)
            | isStrictReflNomCo co ->
                (,) <$> (CoRefl <$> trTy env l1) <*> (CoRefl <$> trTy env l2)
        (Just _, Just _) -> case co of
            R.SymCo c -> do
                (e1, e2) <- splitNomEqPredCo env c
                pure (CoSym e1, CoSym e2)
            R.TransCo c1 c2 -> do
                (e1a, e2a) <- splitNomEqPredCo env c1
                (e1b, e2b) <- splitNomEqPredCo env c2
                let Pair _ mid1 = coercionKind c1
                    Pair mid2 _ = coercionKind c2
                case (eqSides mid1, eqSides mid2) of
                    (Just (m1l, m1r), Just (m2l, m2r)) -> do
                        b1 <- trCastBridge env m1l m2l
                        b2 <- trCastBridge env m1r m2r
                        let cL = maybe (CoTrans e1a e1b) (\b -> CoTrans (CoTrans e1a b) e1b) b1
                            cR = maybe (CoTrans e2a e2b) (\b -> CoTrans (CoTrans e2a b) e2b) b2
                        pure (cL, cR)
                    _ -> failM ("malformed equality-predicate transitivity: " ++ pp co)
            R.TyConAppCo R.Nominal _ [_, _, c1, c2]
                | coercionRole c1 == R.Nominal && coercionRole c2 == R.Nominal ->
                    (,) <$> trCo env c1 <*> trCo env c2
            _ -> failM ("unsupported equality-predicate coercion: " ++ pp co)
        _ -> failM ("expected nominal equality-predicate endpoints: " ++ pp co)

-- | Project a nominal coercion between index types from a 'KCo' between 'KTy' kinds.
mkCoKindDom :: KCo -> Co
mkCoKindDom (KCoRefl (KTy t)) = CoRefl t
mkCoKindDom (KCoTy c) = c
mkCoKindDom (KCoSym k) = CoSym (mkCoKindDom k)
mkCoKindDom (KCoTrans k1 k2) = CoTrans (mkCoKindDom k1) (mkCoKindDom k2)
mkCoKindDom k = CoKindDom k

-- | Translate a 'R.MCoercionN' kind coercion given the source GHC kind.
trMKindCo :: [Bnd] -> R.Type -> R.MCoercionN -> M KCo
trMKindCo env srcKind R.MRefl = KCoRefl <$> trKind env srcKind
trMKindCo env srcKind (R.MCo kc)
    | isStrictReflNomCo kc = do
        let Pair kl _ = coercionKind kc
        unless (kl `eqType` srcKind) $
            failM ("mismatched reflexive kind coercion: " ++ pp kc)
        KCoRefl <$> trKind env srcKind
    | otherwise = trKindCo env kc

-- | Translate a nominal GHC kind coercion into a kernel 'KCo'.
trKindCo :: [Bnd] -> R.Coercion -> M KCo
trKindCo env co = inTypeContext (trKindCo' env co)

trKindCo' :: [Bnd] -> R.Coercion -> M KCo
trKindCo' env co = do
    unless (coercionRole co == R.Nominal) $
        failM ("non-nominal kind coercion: " ++ pp co)
    case co of
        R.Refl k -> KCoRefl <$> trKind env k
        R.GRefl R.Nominal k R.MRefl -> KCoRefl <$> trKind env k
        R.GRefl R.Nominal k (R.MCo kco)
            | isStrictReflNomCo kco -> do
                let Pair kl _ = coercionKind kco
                unless (kl `eqType` typeKind k) $
                    failM ("mismatched reflexive kind coercion in GRefl: " ++ pp co)
                KCoRefl <$> trKind env k
        R.SymCo c -> KCoSym <$> trKindCo env c
        R.TransCo c1 c2 -> trTransKCo env c1 c2
        R.SelCo (R.SelForAll R.SelKind) c -> KCoAllDom <$> trRCo env c
        R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T fc mult arg res -> do
            unless (all ((== R.Nominal) . coercionRole) [fc, mult, arg, res]) $
                failM ("non-nominal component in function-kind coercion: " ++ pp co)
            _ <- trMultCo env mult
            cm <- trCo env fc
            k1 <- trKindCo env arg
            k2 <- trKindCo (BAnon : env) res
            pure $ case (cm, k1, k2) of
                (CoRefl m, KCoRefl a, KCoRefl b) -> KCoRefl (KFun m a b)
                _ -> KCoFunK cm k1 k2
        R.FunCo R.Nominal R.FTF_C_T R.FTF_C_T fc mult arg res -> do
            unless (all ((== R.Nominal) . coercionRole) [fc, mult, arg, res]) $
                failM ("non-nominal component in coercion-arrow kind coercion: " ++ pp co)
            _ <- trMultCo env mult
            _ <- trMatchFlagCo env fc
            (e1, e2) <- splitNomEqPredCo env arg
            kb <- trKindCo (BAnon : env) res
            pure $ case (e1, e2, kb) of
                (CoRefl l, CoRefl r, KCoRefl b) -> KCoRefl (KCoFun l r b)
                _ -> KCoCoFun e1 e2 kb
        R.ForAllCo tv _ _ ma kindCo bodyCo
            | not (isCoVar tv) -> do
                unless (coercionRole bodyCo == R.Nominal) $
                    failM ("non-nominal body in forall kind coercion: " ++ pp co)
                cm <- trCo env ma
                k1 <- trMKindCo env (tyVarKind tv) kindCo
                k2 <- trKindCo (BVar tv : env) bodyCo
                case (cm, k1, k2) of
                    (CoRefl m, KCoRefl a, KCoRefl b) -> pure (KCoRefl (KFun m a b))
                    _ -> do
                        let Pair _ target = coercionKind co
                            Pair _ m2Ghc = coercionKind ma
                            Pair _ b2Ghc = coercionKind bodyCo
                        m2 <- trMatchFlag env m2Ghc
                        ka1 <- trKind env (tyVarKind tv)
                        ka2 <- case kindCo of
                            R.MRefl -> pure ka1
                            R.MCo kc -> trKind env (let Pair _ kr = coercionKind kc in kr)
                        kb2 <- trKind (BVar tv : env) b2Ghc
                        expected <- trKind env target
                        let raw = KCoFunK cm k1 k2
                            rawR = KFun m2 ka2 (adjustFunBody ka1 k1 kb2)
                        if rawR == expected
                            then pure raw
                            else case bridgeCastKind rawR expected of
                                Just br -> pure (KCoTrans raw br)
                                Nothing -> failM ("unsupported simplification of forall kind coercion: " ++ pp co)
            | otherwise -> do
                unless (coercionRole bodyCo == R.Nominal) $
                    failM ("non-nominal body in coercion-forall kind coercion: " ++ pp co)
                _ <- trMatchFlagCo env ma
                (e1, e2) <- case kindCo of
                    R.MRefl -> case eqSides (varType tv) of
                        Just (l, r) -> (,) <$> (CoRefl <$> trTy env l) <*> (CoRefl <$> trTy env r)
                        Nothing -> failM ("unsupported coercion forall in kind: " ++ pp co)
                    R.MCo kc -> splitNomEqPredCo env kc
                kb <- trKindCo (BVar tv : env) bodyCo
                pure $ case (e1, e2, kb) of
                    (CoRefl l, CoRefl r, KCoRefl b) -> KCoRefl (KCoFun l r b)
                    _ -> KCoCoFun e1 e2 kb
        R.KindCo inner -> trReducibleKindCo env co inner
        _ -> do
            let Pair l r = coercionKind co
            kl <- trKind env l
            kr <- trKind env r
            case (kl, kr) of
                (KTy{}, KTy{}) -> KCoTy <$> trCo env co
                _ -> failM ("unsupported kind coercion: " ++ pp co)

-- | Translate reducible 'R.KindCo' forms; irreducible heterogeneous 'R.KindCo' is deferred to Slice 11c.
trReducibleKindCo :: [Bnd] -> R.Coercion -> R.Coercion -> M KCo
trReducibleKindCo env whole inner = case inner of
    R.Refl t -> KCoRefl <$> trKind env (typeKind t)
    R.GRefl _ t R.MRefl -> KCoRefl <$> trKind env (typeKind t)
    R.GRefl _ _ (R.MCo kco) -> trKindCo env kco
    R.SymCo c -> KCoSym <$> trReducibleKindCo env whole c
    R.TransCo c1 c2 -> trTransKCo env (R.KindCo c1) (R.KindCo c2)
    R.SubCo c -> trReducibleKindCo env whole c
    _ -> do
        case coercionRole inner of
            R.Nominal -> do
                _ <- trCo env inner
                pure ()
            R.Representational -> do
                _ <- trRCo env inner
                pure ()
            R.Phantom -> pure ()
        let Pair l r = coercionKind whole
        kl <- trKind env l
        kr <- trKind env r
        if kl == kr
            then pure (KCoRefl kl)
            else case bridgeCastKind kl kr of
                Just br -> pure br
                Nothing -> failM ("irreducible KindCo (deferred to Slice 11c): " ++ pp whole)

-- | Translate a nominal 'R.TransCo' between kinds, bridging cast-proof differences at the shared endpoint.
trTransKCo :: [Bnd] -> R.Coercion -> R.Coercion -> M KCo
trTransKCo env c1 c2 = do
    k1 <- trKindCo env c1
    k2 <- trKindCo env c2
    let Pair _ mid1 = coercionKind c1
        Pair mid2 _ = coercionKind c2
    br <-
        if not (hasCastTy mid1 || hasCastTy mid2)
            then pure Nothing
            else do
                res <- tryM $ do
                    m1 <- trKind env mid1
                    m2 <- trKind env mid2
                    pure (if m1 == m2 then Nothing else bridgeCastKind m1 m2)
                pure (either (const Nothing) id res)
    pure $ case br of
        Just b -> KCoTrans (KCoTrans k1 b) k2
        Nothing -> KCoTrans k1 k2

-- | Translate a nominal coercion.
trCo :: [Bnd] -> R.Coercion -> M Co
trCo env co = inTypeContext (trCo' env co)

trCo' :: [Bnd] -> R.Coercion -> M Co
trCo' env co = case co of
    R.Refl t -> CoRefl <$> trTy env t
    R.GRefl R.Nominal t R.MRefl -> CoRefl <$> trTy env t
    R.GRefl R.Nominal t (R.MCo kco)
        | isStrictReflNomCo kco -> do
            let Pair kl _ = coercionKind kco
            unless (kl `eqType` typeKind t) $
                failM ("mismatched reflexive kind coercion in GRefl: " ++ pp co)
            CoRefl <$> trTy env t
        | isTypeRetGhcKind (typeKind t) -> do
            kt <- trTy env t
            kc <- trKindCo env kco
            let Pair _ r = coercionKind co
            u2 <- trTy env r
            let raw = CoGReflFun kt kc
                rawR = TCast kt kc
            pure $ case bridgeCastTy rawR u2 of
                Just br | rawR /= u2 -> CoTrans raw br
                _ -> raw
        | otherwise -> do
            kt <- trTy env t
            kc <- trCo env kco
            let Pair _ r = coercionKind co
            u2 <- trTy env r
            let raw = CoGRefl kt kc
                rawR = TTm (ECast (unreflect kt) kc)
            pure $ case bridgeCastTy rawR u2 of
                Just br | rawR /= u2 -> CoTrans raw br
                _ -> raw
    R.KindCo _ -> do
        let Pair l r = coercionKind co
        kl <- trKind env l
        kr <- trKind env r
        case (kl, kr) of
            (KTy{}, KTy{}) -> mkCoKindDom <$> trKindCo env co
            _ -> failM ("unsupported KindCo in type coercion position: " ++ pp co)
    R.SymCo c -> CoSym <$> trCo env c
    R.TransCo c1 c2 -> trTransCo env c1 c2
    R.FunCo R.Nominal af1 af2 ma mult cArg cRes
        | isKernelArrCo af1 af2 cArg -> do
            checkFunCoFlags af1 af2 cArg cRes
            let tm = trTermMode (Var.funTyTermMode af1)
            flag <- trMatchFlagCo env ma
            cpi <- trMultCo env mult
            nArg <- trCo env cArg
            nRes <- trCo env cRes
            pure $ case (cpi, nArg, nRes) of
                (CoRefl mp, CoRefl a, CoRefl b) -> CoRefl (TArr tm flag mp a b)
                _ -> CoArr tm flag cpi nArg nRes
        | (af1 == R.FTF_C_T || af1 == R.FTF_C_C)
        , (af2 == R.FTF_C_T || af2 == R.FTF_C_C)
        , Size.isSizePredTy (let Pair l _ = coercionKind cArg in l) -> do
            _ <- trMultCo env mult
            flag <- trMatchFlagCo env ma
            unless (flag == unmatchableTy) $ failM ("matchable size constraint arrow coercion: " ++ pp co)
            nArg <- trCo env cArg
            nRes <- trCo env cRes
            pure $ case (nArg, nRes) of
                (CoRefl p, CoRefl b) -> CoRefl (TSizeArr p b)
                _ -> CoSizeArr nArg nRes
        | (af1 == R.FTF_C_T || af1 == R.FTF_C_C)
        , (af2 == R.FTF_C_T || af2 == R.FTF_C_C)
        , isJust (eqSides (let Pair l _ = coercionKind cArg in l)) -> do
            _ <- trMultCo env mult
            flag <- trMatchFlagCo env ma
            unless (flag == unmatchableTy) $ failM ("matchable constraint arrow coercion: " ++ pp co)
            (e1, e2) <- splitNomEqPredCo env cArg
            b <- trCo (BAnon : env) cRes
            pure $ case (e1, e2, b) of
                (CoRefl l, CoRefl r, CoRefl body) -> CoRefl (TCoArr l r body)
                _ -> CoCoArr e1 e2 b
    R.SelCo (R.SelTyCon k R.Nominal) c
        | Just (tc, _) <- splitTyConApp_maybe (coreFullView (let Pair l _ = coercionKind c in l))
        , tc == Size.delayedTyCon -> case k of
            1 -> CoDelayedSize <$> trRCo env c
            2 -> CoDelayedFn <$> trRCo env c
            _ -> failM ("unsupported Delayed projection index: " ++ pp co)
        | Just cNom <- unSubNomCo c -> case splitTyConApp_maybe (coreFullView (let Pair l _ = coercionKind cNom in l)) of
            Just (tc, _) | tc == Size.sizeUpTyCon && k == 0 -> CoSizeUpDom <$> trCo env cNom
            Just (tc, _) | tc == Size.finTyCon && k == 0 -> CoSizeFinDom <$> trCo env cNom
            Just (tc, _) | (tc == Size.sizeLtTyCon || tc == Size.sizeLeTyCon) && k == 1 -> CoSizeOrdL <$> trCo env cNom
            Just (tc, _) | (tc == Size.sizeLtTyCon || tc == Size.sizeLeTyCon) && k == 2 -> CoSizeOrdR <$> trCo env cNom
            Just (tc, _) | tc == Size.sizeSubTyCon && k == 1 -> CoSizeSubL <$> trCo env cNom
            Just (tc, _) | tc == Size.sizeSubTyCon && k == 2 -> CoSizeSubR <$> trCo env cNom
            _ -> do
                k' <- selTyConIndex c k
                CoNth (nat k') <$> trCo env cNom
        | R.TyConAppCo R.Representational _ cos <- c
        , k < length cos
        , coercionRole (cos !! k) == R.Nominal ->
            trCo env (cos !! k)
    R.SelCo (R.SelFun sel) c
        | Just c' <- selFunNomCo sel c -> trCo env c'
    R.SelCo (R.SelFun R.SelArg) c
        | isSizeArrTy (let Pair l _ = coercionKind c in l) ->
            CoSizeArrDom <$> trRCo env c
        | isKernelArrTy (let Pair l _ = coercionKind c in l) ->
            CoDom <$> trCo env c
        | isDepFunTy (let Pair l _ = coercionKind c in l) ->
            CoDom <$> trCo env c
    R.SelCo (R.SelFun R.SelRes) c
        | isSizeArrTy (let Pair l _ = coercionKind c in l) ->
            CoSizeArrCod <$> trCo env c
        | isKernelArrTy (let Pair l _ = coercionKind c in l) ->
            CoCod <$> trCo env c
    R.SelCo (R.SelForAll R.SelKind) c -> case coercionKind c of
        Pair lty rty -> case (coreFullView lty, coreFullView rty) of
            (R.ForAllTy _ (Bndr v1 _) _, R.ForAllTy _ (Bndr v2 _) _)
                | isTyVar v1 && isTyVar v2 -> do
                    k1 <- trKind env (tyVarKind v1)
                    k2 <- trKind env (tyVarKind v2)
                    case (k1, k2) of
                        (KTy{}, KTy{}) -> CoKindDom . KCoAllDom <$> trRCo env c
                        _ -> failM ("unsupported forall kind selection: " ++ pp co)
            _ -> failM ("unsupported forall kind selection: " ++ pp co)
    R.SelCo (R.SelFun R.SelMult) c
        | isKernelArrTy (let Pair l _ = coercionKind c in l) -> case coercionRole c of
            R.Nominal -> CoSelMult <$> trCo env c
            R.Representational -> CoSelMultR <$> trRCo env c
            R.Phantom -> failM ("phantom coercion in multiplicity selection: " ++ pp co)
    R.InstCo c argCo -> case coercionKind c of
        Pair lty rty -> case (coreFullView lty, coreFullView rty) of
            (R.ForAllTy _ (Bndr v1 _) _, R.ForAllTy _ (Bndr v2 _) _)
                | isCoVar v1 && isCoVar v2 ->
                    case (eqSides (varType v1), eqSides (varType v2), coercionKind argCo) of
                        (Just _, Just _, Pair (R.CoercionTy c1) (R.CoercionTy c2)) ->
                            CoCoInst <$> trCo env c <*> trCo env c1 <*> trCo env c2
                        _ -> failM ("unsupported coercion instantiation: " ++ pp co)
                | not (isCoVar v1) && not (isCoVar v2) ->
                    CoInst <$> trCo env c <*> trCo env argCo
            _ -> failM ("unsupported coercion instantiation: " ++ pp co)
    R.CoVarCo cv | coercionRole co == R.Nominal -> case indexOf cv env of
        Just i -> pure (CoVar (nat i))
        Nothing -> failM ("free coercion variable: " ++ pp cv)
    R.DepFunCo vl vr b dom body -> do
        checkRetBinder b body
        unless (Var.eqDepFunVis vl vr && Var.depFunTermMode vl == Var.depFunTermMode vr && coercionRole body == R.Nominal) $
            failM ("incompatible nominal retained function visibility, mode, or role: " ++ pp co)
        let tm = trTermMode (Var.depFunTermMode vl)
        mp <- trMultTy env (Var.idMult b)
        c <- trCo (BVar b : env) body
        case dom of
            R.MRefl -> CoPi tm (trRetVis vl) (trRetVis vr) mp <$> trLiftedTy env (idType b) <*> pure c
            R.MCo d -> do
                (domain, bridge) <- trRetDomain env vr b d body co
                let raw = CoPiD tm (trRetVis vl) (trRetVis vr) (CoRefl mp) domain c
                pure (maybe raw (CoTrans raw) bridge)
    {- Note [Validating reflexive coercion shortcuts]
    ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
    The kernel projects binder visibility, arrow multiplicity, and Type/Constraint
    distinctions (see Slice 11i). Two distinct Core endpoints can therefore
    translate to the same kernel type. For 'R.ForAllCo', 'R.FunCo', and 'R.AppCo',
    always validate every sub-coercion before collapsing equal translated
    endpoints to 'CoRefl' or 'RCoRefl'. Never short-circuit with 'isReflexiveCo'.
    -}
    R.ForAllCo tv fl1 fl2 ma kindCo bodyCo -> do
        unless (coercionRole bodyCo == R.Nominal) $ failM "wrong body role in nominal forall"
        unless (Var.forAllTermMode fl1 == Var.forAllTermMode fl2) $
            failM ("incompatible termination modes in nominal ForAllCo: " ++ pp co)
        let tm = trTermMode (Var.forAllTermMode fl1)
        if not (isCoVar tv)
            then do
                cm <- trCo env ma
                kco <- trMKindCo env (tyVarKind tv) kindCo
                body <- trCo (BVar tv : env) bodyCo
                case (cm, kco) of
                    (CoRefl flag, KCoRefl k) ->
                        pure $ case body of
                            CoRefl b -> CoRefl (TAll tm flag k b)
                            _ -> CoAll tm flag k body
                    _ -> do
                        let Pair _ target = coercionKind co
                            Pair _ m2Ghc = coercionKind ma
                            Pair _ b2Ghc = coercionKind bodyCo
                        m2 <- trMatchFlag env m2Ghc
                        k1 <- trKind env (tyVarKind tv)
                        k2 <- case kindCo of
                            R.MRefl -> pure k1
                            R.MCo kc -> trKind env (let Pair _ kr = coercionKind kc in kr)
                        b2 <- trLiftedTy (BVar tv : env) b2Ghc
                        expected <- trLiftedTy env target
                        let raw = CoAllD tm cm kco body
                            rawR = TAll tm m2 k2 (adjustAllBody k1 kco b2)
                        if rawR == expected
                            then pure raw
                            else case bridgeCastTy rawR expected of
                                Just br -> pure (CoTrans raw br)
                                Nothing -> failM ("unsupported simplification of ForAllCo endpoint: " ++ pp co)
            else do
                flag <- trMatchFlagCo env ma
                unless (flag == unmatchableTy) $ failM ("matchable coercion forall: " ++ pp co)
                body <- trCo (BVar tv : env) bodyCo
                let Pair l r = coercionKind co
                u1 <- trTy env l
                u2 <- trTy env r
                case (kindCo, body) of
                    (R.MRefl, CoRefl _) | u1 == u2 -> pure (CoRefl u1)
                    (R.MCo kc, CoRefl _)
                        | isStrictReflNomCo kc -> do
                            let Pair kl _ = coercionKind kc
                            unless (kl `eqType` varType tv) $
                                failM ("mismatched reflexive kind coercion in ForAllCo: " ++ pp co)
                            if u1 == u2
                                then pure (CoRefl u1)
                                else failM ("unsupported nominal ForAllCo: " ++ pp co)
                    _ -> do
                        (e1, e2) <- case kindCo of
                            R.MRefl -> case eqSides (varType tv) of
                                Just (t1, t2) -> (,) <$> (CoRefl <$> trTy env t1) <*> (CoRefl <$> trTy env t2)
                                Nothing -> failM ("unsupported nominal ForAllCo: " ++ pp co)
                            R.MCo kc -> splitNomEqPredCo env kc
                        let raw = CoCoArr e1 e2 body
                            Pair _ b2Ghc = coercionKind bodyCo
                        b2 <- trLiftedTy (BVar tv : env) b2Ghc
                        case u2 of
                            TCoArr t2 s2 _ -> do
                                let eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                                    rawR = TCoArr t2 s2 (instCo (shiftTy (Succ Zero) b2) eta)
                                if rawR == u2
                                    then pure raw
                                    else case bridgeCastTy rawR u2 of
                                        Just br -> pure (CoTrans raw br)
                                        Nothing -> failM ("unsupported nominal ForAllCo: " ++ pp co)
                            _ -> failM ("unsupported nominal ForAllCo: " ++ pp co)
    R.AxiomCo rule@(BuiltInRule name _ _ _) args
        | name == fst classAppCongRule -> case args of
            [headCo, argumentCo]
                | checkedBuiltin rule (snd classAppCongRule) args
                , Pair (R.ClassAppTy sel insts dict operand result) _ <- coercionKind headCo -> do
                    _ <- trCo env headCo
                    f <- scopedSelector env sel insts dict operand result
                    argument <- trCo env argumentCo
                    pure (CoCall f [argument])
            _ -> failM "invalid scoped class operand congruence"
    R.AxiomCo rule cs
        | Just flag <- existsRuleFlag R.Nominal rule -> do
            scoped <- existsPremise R.Nominal flag rule cs
            CoExists (trExistsFlag flag) <$> trCo env scoped
    R.AxiomCo rule@(BuiltInRule name _ _ _) cs
        | Just side <- matchableProjectionDirection name ->
            case ordinaryAppProjection_maybe rule cs of
                Just (_, parent) | checkedBuiltin rule (snd (matchableAppProjectionRule side)) cs ->
                    case side of
                        CLeft -> CoAppL <$> trCo env parent
                        CRight -> CoAppR <$> trCo env parent
                _ -> failM ("matchable projection without matching nominal application evidence: " ++ pp co)
    R.AxiomCo rule cos
        | Just tc <- Fam.ordinaryRuleTyCon rule
        , isTypeFamilyTyCon tc -> do
            owner <- sourceFun env tc
            case owner of
                Just _ -> trReducingAxiom env co cos
                Nothing
                    | isJust (lookupUpSlotTc env tc) -> trReducingAxiom env co cos
                    | Just getB <- lambdaFamily tc -> getB >> trReducingAxiom env co cos
                    | Fam.scopedSumHead tc -> trScopedSumAxiom env tc co rule cos
                    | otherwise -> trRegisteredAxiom env rule cos
    R.AxiomCo _ cos | all isReflCo cos -> trReducingAxiom env co cos
    R.TermAppCo f c ->
        if isStrictReflNomCo c
            then CoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
            else trTermAppCo env co (Left f) [c]
    R.AppCo c1 c2
        | Just (hd, args) <- collectTermAppCo c1 [c2] ->
            if all isStrictReflNomCo args
                then CoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
                else trTermAppCo env co hd args
        | isTypeRetGhcKind (typeKind (let Pair l1 _ = coercionKind c1 in l1))
        , Pair (R.CoercionTy co1) (R.CoercionTy co2) <- coercionKind c2 ->
            CoCApp <$> trCo env c1 <*> trCo env co1 <*> trCo env co2
        | isTypeRetGhcKind (typeKind (let Pair l1 _ = coercionKind c1 in l1)) -> do
            k1 <- trCo env c1
            k2 <- trCo env c2
            let Pair leftHead rightHead = coercionKind c1
                castHead R.CastTy{} = True
                castHead _ = False
            if castHead leftHead || castHead rightHead
                then do
                    let Pair leftArg rightArg = coercionKind c2
                        Pair left right = coercionKind co
                    rawLeft <- TApp <$> trTy env leftHead <*> trTy env leftArg
                    rawRight <- TApp <$> trTy env rightHead <*> trTy env rightArg
                    l <- trTy env left
                    r <- trTy env right
                    case (bridgeCastTy l rawLeft, bridgeCastTy rawRight r) of
                        (Just prefix, Just suffix) ->
                            let core = CoApp k1 k2
                                front = if l == rawLeft then core else CoTrans prefix core
                             in pure (if rawRight == r then front else CoTrans front suffix)
                        _ -> failM ("unsupported casted application endpoints: " ++ pp co)
                else pure $ case k1 of
                    CoCon d cos -> CoCon d (cos ++ [k2])
                    CoRefl t -> case tConSpine t of
                        IsConSpine d ts -> CoCon d (map CoRefl ts ++ [k2])
                        _ -> CoApp k1 k2
                    _ -> CoApp k1 k2
    R.LRCo side c -> do
        let Pair l r = coercionKind c
        t1 <- trTy env l
        t2 <- trTy env r
        case (t1, t2) of
            (TApp f _, TApp g _) | rigidHeads f g ->
                case side of
                    CLeft -> CoAppL <$> trCo env c
                    CRight -> CoAppR <$> trCo env c
            _ -> failM ("application projection without two rigid heads: " ++ pp co)
    R.TyConAppCo R.Nominal tc [] | Just t0 <- matchBuiltinTy tc -> pure (CoRefl t0)
    R.TyConAppCo R.Nominal tc [c1, c2] | tc `hasKey` multMulTyConKey -> CoMultMul <$> trMultCo env c1 <*> trMultCo env c2
    R.TyConAppCo R.Nominal tc [c1] | tc == Size.sizeUpTyCon -> CoSizeUp <$> trCo env c1
    R.TyConAppCo R.Nominal tc [c1, c2] | tc == Size.sizeMaxTyCon -> CoSizeMax <$> trCo env c1 <*> trCo env c2
    R.TyConAppCo R.Nominal tc [c1] | tc == Size.finTyCon -> CoSizeFin <$> trCo env c1
    R.TyConAppCo R.Nominal tc [ck, c1, c2] | tc == Size.sizeLtTyCon -> do
        unless (isStrictReflNomCo ck) $ failM ("non-reflexive size kind in <# coercion: " ++ pp co)
        s <- trSizeSort (let Pair k _ = coercionKind ck in k)
        CoSizeLt s <$> trCo env c1 <*> trCo env c2
    R.TyConAppCo R.Nominal tc [ck, c1, c2] | tc == Size.sizeLeTyCon -> do
        unless (isStrictReflNomCo ck) $ failM ("non-reflexive size kind in <=# coercion: " ++ pp co)
        s <- trSizeSort (let Pair k _ = coercionKind ck in k)
        CoSizeLe s <$> trCo env c1 <*> trCo env c2
    R.TyConAppCo R.Nominal tc [cr, c1, c2] | tc == Size.sizeSubTyCon -> do
        let Pair r1 r2 = coercionKind cr
        unless (isStrictReflNomCo cr && r1 `eqType` liftedRepTy && r2 `eqType` liftedRepTy) $
            failM ("non-lifted SizeSub# coercion: " ++ pp co)
        CoSizeSub <$> trCo env c1 <*> trCo env c2
    R.TyConAppCo R.Nominal tc [ck, c1, c2] | tc == Size.delayedTyCon -> do
        unless (isStrictReflNomCo ck) $ failM ("non-reflexive size kind in Delayed coercion: " ++ pp co)
        s <- trSizeSort (let Pair k _ = coercionKind ck in k)
        CoDelayed s <$> trCo env c1 <*> trCo env c2
    R.TyConAppCo R.Nominal sigma [domainCo, R.TyConAppCo R.Nominal family captureCos]
        | Fam.retainedSigmaHead sigma
        , Fam.scopedSumHead family
        , Fam.scopedSumOwner family == Just (tyConName family)
        , isStrictReflNomCo domainCo
        , captureCo : reversedPrefix <- reverse captureCos
        , length reversedPrefix `elem` [0, 4]
        , all isStrictReflNomCo reversedPrefix
        , case captureCo of
            R.CoVarCo{} -> True
            R.SymCo (R.CoVarCo _) -> True
            _ -> False
        , coercionRole captureCo == R.Nominal ->
            do
                let Pair domain _ = coercionKind domainCo
                    endpoints = map coercionKind captureCos
                    leftFamily = mkTyConApp family [l | Pair l _ <- endpoints]
                    rightFamily = mkTyConApp family [r | Pair _ r <- endpoints]
                    lhs = mkTyConApp sigma [domain, leftFamily]
                    rhs = mkTyConApp sigma [domain, rightFamily]
                    Pair actualL actualR = coercionKind co
                unless (eqType lhs actualL && eqType rhs actualR) $
                    failM "retained Sigma transport has different native endpoints"
                unless (isJust (retainedSigmaMask sigma domain leftFamily) && isJust (retainedSigmaMask sigma domain rightFamily)) $
                    failM "retained Sigma transport does not apply the live codomain"
                (dl, _) <- tyConInfoMasked sigma [Just domain, Just leftFamily]
                (dr, _) <- tyConInfoMasked sigma [Just domain, Just rightFamily]
                unless (dl == dr) $ failM "retained Sigma transport changes its declaration"
                CoCon (nat dl) <$> mapM (trCo env) captureCos
    R.TyConAppCo R.Nominal tc cos -> do
        mf <- sourceFun env tc
        case mf of
            Just f ->
                if all isReflCo cos
                    then CoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
                    else trCallCo env co f cos
            Nothing
                | Just (i, upTy) <- lookupUpSlotTc env tc ->
                    if all isReflCo cos
                        then CoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
                        else trCallCoKernelTy env co (EVar (nat i)) upTy cos
                | Just getB <- lambdaFamily tc ->
                    if all isReflCo cos
                        then CoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
                        else do
                            b <- getB
                            (l, lTy) <- lambdaHead env tc b
                            trCallCoKernelTy env co l lTy cos
                | isTypeFamilyTyCon tc -> trFamilyCong env tc cos
            Nothing -> case isPromotedDataCon_maybe tc of
                Just dc -> do
                    let dtc = dataConTyCon dc
                        ntvs = length (tyConTyVars dtc)
                        (paramCos, fieldCos) = splitAt ntvs cos
                    supportedAlgTyCon dtc
                    unless (isVanillaDataCon dc && not (retainedTele dc)) $
                        failM ("coercion over promoted non-vanilla constructor: " ++ pp co)
                    unless (length paramCos == ntvs && length fieldCos == length (dataConOrigArgTys dc)) $
                        failM ("unsaturated promoted constructor coercion: " ++ pp co)
                    mask <- maskOfCos dtc paramCos
                    requireSourceFields mask dc
                    let tyGhcArgs = [l | c <- unmasked mask paramCos, let Pair l _ = coercionKind c]
                    (d, declSlots) <- tyConInfoMasked dtc mask
                    if all isReflCo paramCos
                        then do
                            slotArgs <- mapM (slotArgIn env) declSlots
                            ts' <- (slotArgs ++) <$> mapM (trTy env) tyGhcArgs
                            CoPro (nat d) (nat (dataConTag dc - 1)) ts' <$> mapM (trCo env) fieldCos
                        else case (mask, declSlots, paramCos) of
                            ([Nothing], [], [paramCo])
                                | all isStrictReflNomCo fieldCos ->
                                    trPromotedParamCong env dc co paramCo
                            _ -> failM ("unsupported non-reflexive promoted constructor parameter: " ++ pp co)
                Nothing -> do
                    supportedTyCon tc
                    unless (length cos <= length (tyConTyVars tc)) $
                        failM ("over-saturated type constructor coercion: " ++ pp co)
                    mask <- maskOfCos tc cos
                    (d, declSlots) <- tyConInfoMasked tc mask
                    slotCos <- mapM (fmap CoRefl . slotArgIn env) declSlots
                    CoCon (nat d) . (slotCos ++) <$> mapM (trCo env) (unmasked mask cos)
    _ -> failM ("unsupported nominal coercion: " ++ pp co)

{- Note [Promoted constructor parameter congruence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'CoPro' checks field coercions at fixed constructor parameters. If a
single retained parameter changes, use a retained constructor function
with the original fields. 'CoCall' checks its application at each end of
the actual nominal parameter proof. A beta step at each end connects the
call to its promoted constructor. The kernel checks the retained domain
at 'KType' and checks both beta steps and their composition.

This path requires ordinary closed field types and the same field values
at both ends. The constructor function shifts each closed-over field into
its binder scope. The reflexive-parameter path still uses 'CoPro'.
-}

{- | Rebuild a promoted constructor at each end of a nominal value coercion.
See Note [Promoted constructor parameter congruence].
-}
trPromotedParamCong :: [Bnd] -> DataCon -> R.Coercion -> R.Coercion -> M Co
trPromotedParamCong env dc co paramCo = do
    let Pair leftParam rightParam = coercionKind paramCo
        Pair leftTy rightTy = coercionKind co
        paramKind = typeKind leftParam
        closedField (SField m ty) = isJust (I.elaborateTy Zero Zero m) && isJust (I.elaborateTy Zero Zero ty)
        closedField _ = False
    unless (coercionRole paramCo == R.Nominal && paramKind `eqType` typeKind rightParam) $
        failM "promoted constructor parameter endpoints have different kinds"
    slots <- trSlotsMasked [] [Nothing] dc
    unless (all closedField slots) $
        failM "promoted constructor fields depend on the changing parameter"
    domain <-
        trKind env paramKind >>= \case
            KTy ty -> pure ty
            _ -> failM "promoted constructor parameter is not a value"
    left <- tyExpr env leftTy
    right <- tyExpr env rightTy
    l <- trTy env leftParam
    r <- trTy env rightParam
    case (left, right) of
        (ECon d i [l'] order [] [] fields, ECon d' i' [r'] order' [] [] fields')
            | d == d' && i == i' && l == l' && r == r' && order == order' && fields == fields' -> do
                proof <- trCo env paramCo
                let body = ECon d i [TVar Zero] order [] [] (map (shiftE Zero) fields)
                    wrapper = ELamR ModeP Specified TMultMany domain body
                    beta arg = CoStep (EApp wrapper (unreflect arg))
                pure (chainTrans [CoSym (beta l left), CoCall wrapper [proof], beta r right])
        _ -> failM "promoted constructor parameter coercion changes the constructor or its fields"

-- | The source-table and built-in cases retain their existing reduction proof.
trReducingAxiom :: [Bnd] -> R.Coercion -> [R.Coercion] -> M Co
trReducingAxiom env co cos = do
    unless (all isReflCo cos) (failM "non-reflexive reduction axiom")
    let Pair l r = coercionKind co
    shared <- tryM (unfoldSharedAxiom env l r)
    case shared of
        Right (Just c) -> pure c
        _ -> do
            t1 <- trTy env l
            t2 <- trTy env r
            sig <- currentSig
            let failure = failM ("no reduction for the axiom: " ++ pp co)
            compact <- tryM (abstractFixAxiom env l r t1 (separateNormalForms sig t1 t2))
            case compact of
                Right (Just c) -> pure c
                Right Nothing -> failure
                Left _ -> maybe failure pure (joinWithGroupMembers sig env joinTys t1 t2 <|> joinWithHelpers sig env 4 t1 t2)

{- Note [Checking recursive source-table equations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A source equation for a recursive function can use other members of its
group. Reconstruct the computation in a context that binds its recursive
tuple. The calls on the right then have neutral heads. CoCall can convert
their arguments without unfolding the group again.

For an imported group, first check the selection of its open method using a
variable for the method record. Then check selection from a constructor whose
fields are variables. CoAll abstracts each calculation. CoInst supplies the
actual record, the actual fields and the recursive tuple. Reflect each
witness so its argument is a canonical index. The kernel checks the resulting
coercion with the same rules as any other nominal evidence.
-}

-- | Reconstruct the equation of one member of a recursive group.
abstractFixAxiom :: [Bnd] -> R.Type -> R.Type -> Ty -> Bool -> M (Maybe Co)
abstractFixAxiom env (R.TyConApp tc args) r t1 apart = do
    mf <- sourceFun env tc
    f <- maybe (failM "not a source-table function") pure mf
    let callKind e = trKind e (typeKind (R.TyConApp tc args))
        -- Note [Proxy-wrapped calculations]: a calculation relates two
        -- terms of a value kind. CoAll needs a body of kind Type, so
        -- wrap the calculation in Proxy and select it with CoNth.
        -- When the call kind is not a value kind, the fallback emits
        -- the old unwrapped form. The kernel rejects that form, so the
        -- fallback is a coverage gap and not a soundness risk.
        wrapCalc e binders c = do
            kd <- tryM (callKind e)
            proxyD <- ensureProxyDecl
            pure $ case kd of
                Right (KTy res) -> Just (foldr (CoAll ModeP unmatchableTy) (CoCon (nat proxyD) [CoRefl res, c]) binders)
                _ -> Nothing
    mShared <- M $ \st ->
        Right
            ( case Map.lookup (idName f) (stSharedDefs st) of
                Just sd
                    | SKGroupMember sg j <- sdKind sd
                    , null (sgTypeDeps sg)
                    , null (sgBodyDeps sg)
                    , not (null (sgOpenMethods sg))
                    , Just tupleDef <- Map.lookup (sgKey sg) (stSharedGroups st) ->
                        Just (sg, j, sdClosed tupleDef)
                _ -> Nothing
            , st
            )
    case mShared of
        Just (sg, j, closedG)
            | isNothing (bndOf f env) -> do
                let d = sgDecl sg
                    ids = sgIds sg
                    tys = sgParamTys sg
                    groupTy = TCon (nat d)
                    members = zip ids tys
                    methods = map fst (sgOpenMethods sg)
                    n = length tys
                    (mCurriedTys, mkGroup) = mkGroupCombinator d tys []
                    mEnv = replicate n BAnon ++ env
                    mVars = [EVar (nat (n - 1 - k)) | k <- [0 .. n - 1]]
                    gAtM = foldl EApp mkGroup mVars
                sig <- currentSig
                lhsA <- reflect <$> applyCallArgs mEnv (idType f) (projectGroup gAtM tys j) args
                rhsA <- reflect <$> applyCallArgs mEnv (idType f) (EApp (EVar (nat (n - 1 - j))) gAtM) args
                cA0 <- maybe (failM "shared group method selection failed") pure (joinCall sig lhsA rhsA)
                wA <- wrapCalc mEnv (map KTy mCurriedTys) cA0
                let cA = case wA of
                        Just w -> CoNth (nat 1) (foldl (\acc t -> CoInst acc (CoRefl t)) w (map reflect methods))
                        Nothing -> foldl (\acc t -> CoInst acc (CoRefl t)) (foldr (CoAll ModeP unmatchableTy . KTy) cA0 mCurriedTys) (map reflect methods)
                    scoped = BGroup d members : env
                leftB <- reflect <$> applyCallArgs scoped (idType f) (EApp (methods !! j) (EVar Zero)) args
                rightB <- trTy scoped r
                case joinCall sig leftB rightB of
                    Just cB0 -> do
                        wB <- wrapCalc scoped [KTy groupTy] cB0
                        let cB = case wB of
                                Just w -> CoNth (nat 1) (CoInst w (CoRefl (reflect closedG)))
                                Nothing -> CoInst (CoAll ModeP unmatchableTy (KTy groupTy) cB0) (CoRefl (reflect closedG))
                        pure (Just (CoTrans cA cB))
                    Nothing | apart -> pure Nothing
                    Nothing -> failM "no open reduction for shared group method"
        _ -> do
            (d, members) <- case bndOf f env of
                Just (_, BDefGroup _ d members _ _ _) -> pure (d, members)
                _ -> do
                    group <- M $ \st ->
                        Right
                            ( do
                                modl <- nameModule_maybe (idName f)
                                pairs <- Map.lookup modl (stExternalGroups st) >>= Map.lookup (idName f)
                                ECase _ (EFix (TCon d) _) _ _ <- Map.lookup (idName f) (stExternalMembers st)
                                Just (d, map fst pairs)
                            , st
                            )
                    (d, vars) <- maybe (failM "not an imported recursive method") pure group
                    tys <- mapM (trTy [] . idType) vars
                    pure (natToInt d, zip vars tys)
            projection <- varRef env f
            case projection of
                ECase q table@(EFix t body) field alts -> do
                    let scoped = BGroup d members : env
                        open = ECase (shiftTy Zero q) body (shiftTy Zero field) (map (shiftE Zero) alts)
                    right <- trTy scoped r
                    sig <- currentSig
                    (front, entry, inner) <- case body of
                        ELet _ methodTy methodTable@(ECon md mi ts tags xs kos bodies) fields -> do
                            j <- maybe (failM "method missing from its table") pure (elemIndex f (map fst members))
                            let tys = map (TArr ModeP unmatchableTy TMultMany t . snd) members
                                select tab = projectGroup tab tys j
                                symbolic = EFix t (ELet TMultMany methodTy (EVar (Succ Zero)) fields)
                                start = ECase (shiftTy Zero q) symbolic (shiftTy Zero field) (map (shiftE Zero) alts)
                                finish = EApp (select (EVar Zero)) symbolic
                            input <- reflect <$> applyCallArgs (BAnon : env) (idType f) start args
                            target <- reflect <$> applyCallArgs (BAnon : env) (idType f) finish args
                            small <- maybe (failM "method template did not select its field") pure (joinCall sig input target)
                            let n = length tys
                                params = map (EVar . nat) (reverse [0 .. n - 1])
                                argsEnv = replicate n BAnon ++ scoped
                                selfArg = EVar (nat n)
                                values = ECon md mi ts tags xs kos params
                            inputField <- reflect <$> applyCallArgs argsEnv (idType f) (EApp (select values) selfArg) args
                            targetField <- reflect <$> applyCallArgs argsEnv (idType f) (EApp (params !! j) selfArg) args
                            selected <- maybe (failM "method table projection did not reduce") pure (joinCall sig inputField targetField)
                            wSmall <- wrapCalc (BAnon : env) [KTy methodTy] small
                            wSel <- wrapCalc argsEnv (map KTy tys) selected
                            let nthOf = CoNth (nat 1)
                                instSmall = case wSmall of
                                    Just w -> nthOf (CoInst w (CoRefl (reflect methodTable)))
                                    Nothing -> CoInst (CoAll ModeP unmatchableTy (KTy methodTy) small) (CoRefl (reflect methodTable))
                                abstractFields = fromMaybe (foldr (CoAll ModeP unmatchableTy . KTy) selected tys) wSel
                                instantiated = foldl (\acc t -> CoInst acc (CoRefl t)) abstractFields (map reflect bodies)
                                instanceFields = maybe instantiated (const (nthOf instantiated)) wSel
                            pure (instSmall, Just instanceFields, EApp (bodies !! j) (EVar Zero))
                        _ -> do
                            (small, _) <- maybe (failM "fixed point did not step") pure (stepTy sig t1)
                            pure (small, Nothing, open)
                    left <- reflect <$> applyCallArgs scoped (idType f) inner args
                    case joinCall sig left right of
                        Just c -> do
                            let calculation = maybe c (\p -> CoTrans p c) entry
                            wCalc <- wrapCalc scoped [KTy t] calculation
                            pure . Just . CoTrans front $ case wCalc of
                                Just w -> CoNth (nat 1) (CoInst w (CoRefl (reflect table)))
                                Nothing -> CoInst (CoAll ModeP unmatchableTy (KTy t) calculation) (CoRefl (reflect table))
                        Nothing | apart -> pure Nothing
                        Nothing -> failM "no open reduction for method"
                _ -> failM "not a fixed-point projection"
abstractFixAxiom _ _ _ _ _ = failM "not a source-table application"

{- | Compare equal call heads before reducing their arguments independently.
All evidence consists of ordinary congruences and checked kernel steps.
-}
joinCall :: Sig -> Ty -> Ty -> Maybe Co
joinCall sig = go fuel True
  where
    go n leftFirst l r
        | l == r = Just (CoRefl l)
        | n <= 0 = Nothing
        | otherwise = case (l, r) of
            (TPro d j ts fs, TPro d' j' us gs)
                | d == d' && j == j' && ts == us ->
                    CoPro d j ts <$> fields fs gs
            (TTm le, TTm re)
                | (f, xs@(_ : _)) <- spine le []
                , (g, ys) <- spine re []
                , length xs == length ys && f == g ->
                    CoCall f <$> fields (map argTy xs) (map argTy ys)
            (TTm le, TTm re) ->
                let left = Left <$> stepExpr sig le
                    right = Right <$> stepExpr sig re
                 in case if leftFirst then left <|> right else right <|> left of
                        Just (Left e) -> stepLeft le e
                        Just (Right e) -> stepRight re e
                        Nothing -> Nothing
            (TTm le, _) -> stepExpr sig le >>= stepLeft le
            (_, TTm re) -> stepExpr sig re >>= stepRight re
            _
                | IsConSpine d ts <- tConSpine l
                , IsConSpine j us <- tConSpine r
                , d == j ->
                    CoCon d <$> fields ts us
            _ -> Nothing
      where
        fields ts us
            | length ts == length us = zipWithM (go (n - 1) True) ts us
            | otherwise = Nothing
        stepLeft e e' = do
            c <- go (n - 1) False (reflect e') r
            pure (prepend (CoStep e e') c)
        stepRight e e' = do
            c <- go (n - 1) True l (reflect e')
            pure (append c (CoSym (CoStep e e')))
    spine (EApp f x) xs = spine f (x : xs)
    spine f xs = (f, xs)
    -- CoCall uses unreflect to reconstruct the argument. An arbitrary raw ETy
    -- or constructor with a noncanonical field must retain its syntax.
    argTy e@ETy{} = TTm e
    argTy e@ECon{} = let t = reflect e in if unreflect t == e then t else TTm e
    argTy e = reflect e
    prepend c (CoRefl _) = c
    prepend c d = CoTrans c d
    append (CoRefl _) d = d
    append c d = CoTrans c d

{- Note [Promoted open family normalization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A stuck ordinary family at a promoted kind has no term inhabitant in the
kernel. Normalize an application only when the loaded open equation has
a fixed datatype carrier, a closed nominal discriminator, and a promoted
constructor RHS. The branch variables occur once in the application and
once in the RHS. Expansion therefore visits only the existing captures
and a finite constructor tree. An ordinary family with result Type still
uses its kernel equation table.

When GHC supplies an axiom use, authenticate the native endpoints before
checking that both normalize to the same kernel type. For congruence, each
fixed column needs reflexive nominal evidence. Use the translated capture
coercions in the corresponding leaves of the constructor tree. The kernel
checks this normalized syntax. The separately reported native equations
identify the source correspondence to replay against the pinned interfaces.
-}

-- | Authenticate a promoted equation and check the constructor declarations it uses.
trPromotedFamilyUse :: TyCon -> [R.Type] -> M (Fam.FamilyUse, CoAxBranch, [(Var, Int)])
trPromotedFamilyUse tc args = do
    families <- M (\st -> Right (stFamily st, st))
    result@(use, branch, captures) <- either failM pure (Fam.promotedFamilyUse families tc args)
    case splitTyConApp_maybe (coreFullView (typeKind (Fam.useRhs use))) of
        Just (carrier, []) -> do
            supportedAlgTyCon carrier
            (_, slots) <- tyConInfoMasked carrier []
            unless (null slots) $ failM "promoted family result carrier has declaration slots"
        _ -> failM "promoted family result carrier is not a fixed datatype"
    let template = coAxBranchRHS branch
    _ <- trPromotedRhs (map (fmap (const ())) captures) (\_ _ _ -> ()) template
    recordFamilyNormalization tc use
    pure result

-- | Check a closed-head equation before translating its saturated constructor.
trAppliedPromotedFamilyUse :: TyCon -> [R.Type] -> M Fam.FamilyUse
trAppliedPromotedFamilyUse tc args = do
    families <- M (\st -> Right (stFamily st, st))
    use <- either failM pure (Fam.appliedPromotedFamilyUse families tc args)
    recordFamilyNormalization tc use
    pure use

-- | Record the exact native equation used in the normalized kernel binding.
recordFamilyNormalization :: TyCon -> Fam.FamilyUse -> M ()
recordFamilyNormalization tc use = do
    let identity name = case nameModule_maybe name of
            Just m -> pp (moduleUnit m) ++ ":" ++ moduleNameString (moduleName m) ++ "." ++ getOccString name
            Nothing -> getOccString name
        equation =
            "family "
                ++ identity (tyConName tc)
                ++ " axiom "
                ++ identity (Fam.useAxiom use)
                ++ " "
                ++ pp (Fam.useLhs use)
                ++ " => "
                ++ pp (Fam.useRhs use)
    M $ \st ->
        let line = stCurrentOwner st ++ " " ++ unwords (words equation)
         in length line `seq` Right ((), st{stFamilyNormalizations = Set.insert line (stFamilyNormalizations st)})

-- | Translate the validated constructor template over its supplied capture leaves.
trPromotedRhs :: [(Var, a)] -> (Nat -> Nat -> [a] -> a) -> R.Type -> M a
trPromotedRhs captures constructor t = case coreFullView t of
    R.TyVarTy v -> maybe (failM "unbound promoted family capture in RHS") pure (lookup v captures)
    R.TyConApp tc fields
        | Just dc <- isPromotedDataCon_maybe tc -> do
            let owner = dataConTyCon dc
            supportedAlgTyCon owner
            unless
                ( null (tyConTyVars owner)
                    && isVanillaDataCon dc
                    && not (retainedTele dc)
                    && length fields == length (dataConOrigArgTys dc)
                )
                (failM "unsupported promoted family RHS constructor")
            (d, declSlots) <- tyConInfoMasked owner []
            slots <- trSlotsMasked declSlots [] dc
            unless (null declSlots && all (not . isPrimSlot) slots) $
                failM "promoted family RHS constructor has declaration or primitive slots"
            constructor (nat d) (nat (dataConTag dc - 1)) <$> mapM (trPromotedRhs captures constructor) fields
    _ -> failM "promoted family RHS is not a constructor template"

-- | Prove equality of the normalized endpoints of an authenticated native axiom.
trNormalizedFamilyAxiom :: [Bnd] -> Fam.FamilyUse -> Fam.FamilyUse -> M Co
trNormalizedFamilyAxiom env native use = do
    let tc = Fam.familyTyCon (Fam.useDecl native)
        args = Fam.useLhs native
    unless (Fam.useAxiom use == Fam.useAxiom native && eqType (Fam.useRhs use) (Fam.useRhs native)) $
        failM "native family axiom does not match the selected normalization equation"
    l <- trTy env (mkTyConApp tc args)
    r <-
        if Fam.constraintNormalizationApplication tc args
            then trConstraintRhs env native
            else trTy env (Fam.useRhs native)
    unless (l == r) $ failM "normalized family axiom has unequal endpoints"
    pure (CoRefl l)

-- | Translate the congruence through the same authenticated promoted constructor RHS.
trPromotedFamilyCong :: [Bnd] -> TyCon -> [R.Coercion] -> [R.Type] -> [R.Type] -> M Co
trPromotedFamilyCong env tc cos lhs rhs = do
    (lUse, branch, captures) <- trPromotedFamilyUse tc lhs
    (rUse, _, _) <- trPromotedFamilyUse tc rhs
    let capPositions = map snd captures
        columns = zip3 [0 ..] cos (zip lhs rhs)
    unless
        ( Fam.useAxiom lUse == Fam.useAxiom rUse
            && all (\(i, c, (l, r)) -> elem i capPositions || (isStrictReflNomCo c && eqType l r)) columns
        )
        (failM "promoted family congruence changes its selected equation or fixed columns")
    capCos <- forM captures $ \(v, i) -> case drop i columns of
        (_, c, (l, r)) : _ -> do
            c' <- trCo env c
            l' <- trTy env l
            r' <- trTy env r
            pure (v, (c', l', r'))
        [] -> failM "promoted family congruence omits a capture"
    (proof, l, r) <- trPromotedRhs capCos promotedCong (coAxBranchRHS branch)
    l' <- trTy env (Fam.useRhs lUse)
    r' <- trTy env (Fam.useRhs rUse)
    unless (l == l' && r == r') $
        failM "translated promoted family congruence has different endpoints"
    pure proof
  where
    promotedCong d j fields =
        let (cos', ls, rs) = unzip3 fields
         in (CoPro d j [] cos', TPro d j [] ls, TPro d j [] rs)

{- Note [Congruence for an ignored family capture]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The arm of a retained constructor match can supply a nominal proof between
its input and that constructor. An open family can ignore that input and
reduce at both ends to the same constructor with the same indices. Retain the
supplied proof even though the result does not depend on it. Use CoCall at a
constant lambda with the operand's carrier as its domain. The two CoStep
proofs check the beta steps. CoTrans checks the actual CoCall endpoints
against those applications. This works at a value kind.
-}

-- | Translate congruence in one ignored operand of an applied-carrier equation.
trAppliedPromotedFamilyCong :: [Bnd] -> TyCon -> [R.Coercion] -> [R.Type] -> [R.Type] -> M Co
trAppliedPromotedFamilyCong env tc cos lhs rhs = do
    lUse <- trAppliedPromotedFamilyUse tc lhs
    rUse <- trAppliedPromotedFamilyUse tc rhs
    let lResult = Fam.useRhs lUse
        rResult = Fam.useRhs rUse
    unless
        ( Fam.useAxiom lUse == Fam.useAxiom rUse
            && Fam.useBranch lUse == Fam.useBranch rUse
            && eqType lResult rResult
        )
        (failM "applied promoted family congruence changes its equation or result indices")
    result <- trTy env lResult
    result' <- trTy env rResult
    unless (result == result') $
        failM "translated applied promoted family congruence has different results"
    let nonReflexive =
            [ (i, c, l, r)
            | (i, c, (l, r)) <- zip3 [0 ..] cos (zip lhs rhs)
            , not (isStrictReflNomCo c && eqType l r)
            ]
    case nonReflexive of
        [] -> pure (CoRefl result)
        [(i, c, l, r)] -> do
            branch <- case drop (Fam.useBranch lUse) (Fam.familyBranches (Fam.useDecl lUse)) of
                (_, branch) : _ -> pure branch
                [] -> failM "applied promoted family congruence has no selected branch"
            case drop i (coAxBranchLHS branch) of
                pat : _
                    | R.TyVarTy v <- coreFullView pat
                    , v `elem` coAxBranchTyVars branch
                    , not (v `elemVarSet` tyCoVarsOfType (coAxBranchRHS branch)) -> pure ()
                _ -> failM "applied promoted family congruence requires a single ignored operand"
            let domain = typeKind l
            case (splitTyConApp_maybe (coreFullView domain), splitTyConApp_maybe (coreFullView (typeKind lResult))) of
                (Just (operandHead, operandArgs), Just (carrierHead, carrierArgs))
                    | operandHead == carrierHead
                    , length operandArgs == length carrierArgs
                    , eqType domain (typeKind r)
                    , not (eqType l r) -> pure ()
                _ -> failM "applied promoted family congruence has mismatched operand endpoints"
            domain' <- trLiftedTy env domain
            l' <- trTy env l
            r' <- trTy env r
            proof <- trCo env c
            let ctor = unreflect result
                constant = ELam ModeP TMultMany domain' (shiftE Zero ctor)
                beta arg = CoStep (EApp constant (unreflect arg)) ctor
            pure (chainTrans [CoSym (beta l'), CoCall constant [proof], beta r'])
        _ -> failM "applied promoted family congruence requires a single ignored operand"

-- | A family application accepts only nominal congruence, including under SubCo.
trFamilyCong :: [Bnd] -> TyCon -> [R.Coercion] -> M Co
trFamilyCong env tc cos = do
    unless (length cos == length (tyConTyVars tc) && all ((== R.Nominal) . coercionRole) cos) (failM "family congruence arity or role mismatch")
    let lhs = [l | c <- cos, let Pair l _ = coercionKind c]
        rhs = [r | c <- cos, let Pair _ r = coercionKind c]
    if Fam.promotedResultFamily tc lhs || Fam.promotedResultFamily tc rhs
        then trPromotedFamilyCong env tc cos lhs rhs
        else
            if Fam.appliedPromotedResultFamily tc lhs || Fam.appliedPromotedResultFamily tc rhs
                then trAppliedPromotedFamilyCong env tc cos lhs rhs
                else do
                    mask <- maskOfCos tc cos
                    checkFamilyClassifierMask tc lhs mask
                    checkFamilyClassifierMask tc rhs mask
                    resolved <- trFamilyApplication env tc lhs mask
                    case resolved of
                        Left use
                            | all isStrictReflNomCo cos && eqTypes lhs rhs ->
                                CoRefl <$> trConstraintRhs env use
                            | otherwise -> failM "normalized constraint congruence requires reflexive nominal arguments"
                        Right (f, declSlots) -> do
                            slotCos <- mapM (fmap CoRefl . slotArgIn env) declSlots
                            CoFamilyCong (nat f) . (slotCos ++) <$> mapM (trCo env) (unmasked mask cos)

-- | Translate reduction of the checked sum equation at unchanged arguments.
trScopedSumAxiom :: [Bnd] -> TyCon -> R.Coercion -> CoAxiomRule -> [R.Coercion] -> M Co
trScopedSumAxiom env family co (BranchedAxiom ax 0) argCos
    | coAxiomRole ax == R.Nominal
    , all isStrictReflNomCo argCos = do
        (name, binders, _, rhs) <- checkedSumEquation family
        let args = [arg | c <- argCos, let Pair arg _ = coercionKind c]
            Pair l r = coercionKind co
        either failM pure (Fam.checkArgumentKinds binders args)
        let expected = TySubst.substTy (TySubst.zipTvSubst binders args) rhs
        unless
            (coAxiomName ax == name && eqType l (mkTyConApp family args) && eqType r expected)
            $ failM "retained sum axiom does not match the live equation"
        l' <- trTy env l
        r' <- trTy env r
        unless (l' == r') $ failM "retained sum equation has different translated endpoints"
        pure (CoRefl l')
trScopedSumAxiom _ _ _ _ _ = failM "retained sum axiom needs reflexive nominal arguments"

{- | Resolve the authentic branch, specialize the kind mask and reorder its captures.
See Note [Form A family slot ordering].
-}
trRegisteredAxiom :: [Bnd] -> CoAxiomRule -> [R.Coercion] -> M Co
trRegisteredAxiom env rule cos = do
    families <- M (\st -> Right (stFamily st, st))
    use <- either failM pure (Fam.decodeFamily families rule cos)
    let tc = Fam.familyTyCon (Fam.useDecl use)
    let args = Fam.useLhs use
    if Fam.promotedResultFamily tc args
        then do
            (selected, _, _) <- trPromotedFamilyUse tc args
            trNormalizedFamilyAxiom env use selected
        else
            if Fam.appliedPromotedResultFamily tc args
                then do
                    selected <- trAppliedPromotedFamilyUse tc args
                    trNormalizedFamilyAxiom env use selected
                else trLiftedFamilyAxiom env use

-- | Translate an authenticated axiom for a family with a lifted result.
trLiftedFamilyAxiom :: [Bnd] -> Fam.FamilyUse -> M Co
trLiftedFamilyAxiom env use = do
    let decl = Fam.useDecl use
        tc = Fam.familyTyCon decl
        mask = maskOf tc (Fam.useLhs use)
    case Fam.closedCoveringBranch decl of
        Just b -> do
            (f, declSlots) <- tyConInfoMasked tc mask
            (_, cover) <- trFamilyRule [] [] mask b
            let MkFamilyRule _ candidates rhs = cover
            lhs <- mapM (trTy env) (Fam.useLhs use)
            result <- trTy env (Fam.useRhs use)
            unless
                ( null declSlots
                    && all isNothing mask
                    && substParamsList (revTys lhs) (patternArgs Zero candidates) == lhs
                    && substParams (revTys lhs) rhs == result
                )
                $ failM "closed family covering equation has different instantiated endpoints"
            pure (CoFamily (nat f) Zero lhs lhs)
        Nothing -> do
            checkFamilyClassifierMask tc (Fam.useLhs use) mask
            let branches = Fam.specializedBranches mask decl
            (i, b) <- case [(j, branch) | (j, (sourceIndex, (_, branch))) <- zip [0 ..] branches, sourceIndex == Fam.useBranch use] of
                [(j, branch)] -> pure (j, branch)
                _ -> failM "canonical family branch is absent at this kind specialization"
            resolved <- trFamilyApplication env tc (Fam.useLhs use) mask
            case resolved of
                Left selected -> trNormalizedFamilyAxiom env use selected
                Right (f, declSlots) -> do
                    (slotKs, _) <- trDeclSlotKinds declSlots
                    (vars, _) <- trFamilyRule declSlots slotKs mask b
                    slotArgs <- mapM (slotArgIn env) declSlots
                    let inst = zip (coAxBranchTyVars b) (Fam.useArguments use)
                    args <- mapM (\v -> maybe (failM "family substitution omits captured variable") (trTy env) (lookup v inst)) vars
                    lhs <- mapM (trTy env) (unmasked mask (Fam.useLhs use))
                    pure (CoFamily (nat f) (nat i) (slotArgs ++ args) (slotArgs ++ lhs))

{- | Represent every branch using a fresh variable at each first-order pattern leaf.
See Note [Form A family slot ordering].
-}
trFamilyRule :: [DeclSlot] -> [Kind] -> [Maybe R.Type] -> CoAxBranch -> M ([Var], FamilyRule)
trFamilyRule declSlots slotKs mask branch = do
    let lhs = coAxBranchLHS branch
        tvs = coAxBranchTyVars branch
        p = length declSlots
    unless (length mask == length lhs && null (cab_eta_tvs branch) && null (coAxBranchCoVars branch) && coAxBranchRoles branch == replicate (length tvs) R.Nominal) (failM "unsupported family branch telescope")
    fixed <- foldM fixKind [] [(t, k) | (t, Just k) <- zip lhs mask]
    let fixedSubst = TySubst.zipTvSubst (map fst fixed) (map snd fixed)
        free = filter (\v -> isNothing (lookup v fixed)) tvs
        ksub
            | hasDatatypeClassifier mask = foldl refreshKind fixedSubst free
            | otherwise = fixedSubst
        patternEnv = map BVar free
    pairs <- forM (unmasked mask lhs) $ \field -> do
        let pat = TySubst.substTy ksub field
        checkPromotedPattern pat
        trTy patternEnv pat >>= patternOf free
    let captures = concatMap snd pairs
    unless (length (nub captures) == length captures && length captures == length free && all (`elem` free) captures) (failM "family patterns must determine every branch variable exactly once")
    let slotEnv = reverse (map declSlotBnd declSlots)
    (captureKinds, rhsEnv) <- trParamKindsIn slotEnv ksub captures
    let allBinds = slotKs ++ captureKinds
        allPats = replicate p Capture ++ map fst pairs
    rhs <- trLiftedTy rhsEnv (TySubst.substTy ksub (coAxBranchRHS branch))
    pure (captures, MkFamilyRule allBinds allPats rhs)
  where
    -- Substitute classifier arguments in each surviving variable's kind in
    -- declaration order. Preserve identity for the native axiom's captures.
    refreshKind subst v =
        let kind = TySubst.substTy subst (tyVarKind v)
         in TySubst.extendTvSubstAndInScope subst v (R.TyVarTy (Var.setVarType v kind))
    fixKind acc (p, k) = case coreFullView p of
        R.TyVarTy v | v `elem` coAxBranchTyVars branch -> case lookup v acc of
            Nothing -> pure ((v, k) : acc)
            Just prev | eqType prev k -> pure acc
            _ -> failM "inconsistent family kind specialization"
        actual | eqType actual k -> pure acc
        _ -> failM "unsupported family specialization at a fixed kind pattern"
    -- Check the native telescope before trTy can mask parameters or add declaration slots.
    checkPromotedPattern t = case splitTyConApp_maybe (coreFullView t) of
        Nothing -> pure ()
        Just (tc, args) -> do
            forM_ (isPromotedDataCon_maybe tc) $ \dc -> do
                let owner = dataConTyCon dc
                supportedAlgTyCon owner
                unless
                    ( null declSlots
                        && null (tyConTyVars owner)
                        && isVanillaDataCon dc
                        && not (retainedTele dc)
                        && length args == length (dataConOrigArgTys dc)
                    )
                    (failM ("unsupported promoted constructor in a family pattern: " ++ pp t))
            mapM_ checkPromotedPattern args
    patternOf free (TVar n) = case drop (natToInt n) free of
        v : _ -> pure (Capture, [v])
        [] -> failM "unbound family pattern variable"
    patternOf free (TPro d j [] fields) = do
        sub <- mapM (patternOf free) fields
        pure (Promoted d j (map fst sub), concatMap snd sub)
    patternOf free t = case tConSpine t of
        IsConSpine d ts -> do
            sub <- mapM (patternOf free) ts
            pure (Constructor d (map fst sub), concatMap snd sub)
        _ -> failM "family pattern requires a generative type constructor or a variable"

-- | Unwrap 'R.SubCo' layers around a nominal coercion for a nominal 'R.SelTyCon' projection.
unSubNomCo :: R.Coercion -> Maybe R.Coercion
unSubNomCo c
    | coercionRole c == R.Nominal = Just c
unSubNomCo (R.SubCo c) = Just c
unSubNomCo (R.Refl t) = Just (R.Refl t)
unSubNomCo (R.GRefl _ t R.MRefl) = Just (R.Refl t)
unSubNomCo (R.SymCo c) = R.SymCo <$> unSubNomCo c
unSubNomCo (R.TransCo c1 c2) = R.TransCo <$> unSubNomCo c1 <*> unSubNomCo c2
unSubNomCo _ = Nothing

{- | Simplify a nominal @SelCo:Fun@ over a reflexive, symmetric, transitive, or 'R.FunCo' coercion.
Matchability selection ('R.SelMatch') is nominal even over representational function coercions.
-}
selFunNomCo :: R.FunSel -> R.Coercion -> Maybe R.Coercion
selFunNomCo sel c = case c of
    R.Refl t -> selFunTy sel t
    R.GRefl R.Nominal t R.MRefl -> selFunTy sel t
    R.GRefl R.Representational t R.MRefl
        | sel == R.SelMatch || sel == R.SelMult -> selFunTy sel t
    R.SubCo c1
        | sel == R.SelMatch || sel == R.SelMult -> selFunNomCo sel c1
    R.SymCo c1 -> R.SymCo <$> selFunNomCo sel c1
    R.TransCo c1 c2 -> R.TransCo <$> selFunNomCo sel c1 <*> selFunNomCo sel c2
    R.FunCo R.Nominal _ _ ma mult cArg cRes -> case sel of
        R.SelMatch -> Just ma
        R.SelMult -> Just mult
        R.SelArg -> Just cArg
        R.SelRes -> Just cRes
    R.FunCo R.Representational _ _ ma mult _ _
        | sel == R.SelMatch && coercionRole ma == R.Nominal -> Just ma
        | sel == R.SelMult && coercionRole mult == R.Nominal -> Just mult
    _ -> Nothing
  where
    selFunTy s t
        | Just t' <- coreView t = selFunTy s t'
    selFunTy R.SelMatch (R.FunTy _ ma _ _ _) = Just (R.Refl ma)
    selFunTy R.SelMult (R.FunTy _ _ mult _ _) = Just (R.Refl mult)
    selFunTy R.SelArg (R.FunTy _ _ _ a _) = Just (R.Refl a)
    selFunTy R.SelRes (R.FunTy _ _ _ _ r) = Just (R.Refl r)
    selFunTy _ _ = Nothing

{- | Translate a GHC 'R.SelTyCon' index @k@ over @c@ to the kernel 'CoNth'
index, dropping masked @Type@ parameters and adding leading Form A slot
parameters (or dropping all universal parameters for a promoted data
constructor).
-}
selTyConIndex :: R.Coercion -> Int -> M Int
selTyConIndex c k = case splitTyConApp_maybe (let Pair l _ = coercionKind c in l) of
    Just (tc, args)
        | Just dc <- isPromotedDataCon_maybe tc ->
            let nu = length (dataConUnivTyVars dc)
             in if k < nu
                    then failM ("SelCo selecting a universal type parameter of a promoted constructor: " ++ pp c)
                    else pure (k - nu)
        | isAlgTyCon tc || isTypeFamilyTyCon tc -> do
            let mask = maskOf tc args
            if k < length mask && isJust (mask !! k)
                then failM ("SelCo selecting a masked Type parameter: " ++ pp c)
                else do
                    (_, declSlots) <- tyConInfoMasked tc mask
                    pure (length declSlots + k - length (filter isJust (take k mask)))
        | otherwise ->
            let mask = maskOf tc args
             in if k < length mask && isJust (mask !! k)
                    then failM ("SelCo selecting a masked Type parameter: " ++ pp c)
                    else pure (k - length (filter isJust (take k mask)))
    _ -> pure k

-- | Whether a GHC 'R.FunTy' flag and argument type translate to a kernel arrow ('TArr').
isKernelArrFlag :: R.FunTyFlag -> R.Type -> Bool
isKernelArrFlag R.FTF_T_T _ = True
isKernelArrFlag R.FTF_T_C _ = True
isKernelArrFlag R.FTF_Logical _ = True
isKernelArrFlag af a
    | af == R.FTF_C_T || af == R.FTF_C_C = isNothing (getEqPredTys_maybe a) && not (Size.isSizePredTy a)
    | otherwise = False

-- | Whether a GHC type translates to a kernel arrow ('TArr').
isKernelArrTy :: R.Type -> Bool
isKernelArrTy t
    | Just t' <- coreView t = isKernelArrTy t'
isKernelArrTy (R.FunTy af _ _ a _) = isKernelArrFlag af a
isKernelArrTy _ = False

-- | Whether a GHC type translates to a kernel size-predicate arrow ('TSizeArr').
isSizeArrTy :: R.Type -> Bool
isSizeArrTy t
    | Just t' <- coreView t = isSizeArrTy t'
isSizeArrTy (R.FunTy af _ _ a _) = (af == R.FTF_C_T || af == R.FTF_C_C) && Size.isSizePredTy a
isSizeArrTy _ = False

-- | Whether a GHC type is a retained dependent function type ('R.DepFunTy').
isDepFunTy :: R.Type -> Bool
isDepFunTy t
    | Just t' <- coreView t = isDepFunTy t'
isDepFunTy R.DepFunTy{} = True
isDepFunTy _ = False

{- Note [Cast-proof bridging]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC's 'mkCastTy' and coercion optimiser simplify cast-proof terms under
coercion-proof irrelevance (for example collapsing @(y |> sym c) |> c@ to @y@,
or rewriting the cast proof on one side of 'R.TransCo'). The kernel compares
types syntactically, so 'bridgeCastTy' reconstructs a checked nominal coercion
between two translated types that agree up to cast proofs:

  * value-kinded casts ('TTm (ECast e c)') via 'stripCastTys' and 'CoGRefl';
  * higher-kinded casts ('TCast h scoped') via 'stripFunCastTys' and 'CoGReflFun';
  * structural congruences through 'TArr', 'TPi' (both equal-domain 'CoPi' and
    varying-domain 'CoPiD' with 'CoPi' fixup), 'TAll', 'TExists', 'TFam'
    ('CoFamilyCong'), 'TPro', 'TCon'/'TApp', 'TTm' calls ('CoCall'), and
    'ECase'/'ECaseR' ('CoCase'/'CoCaseR').

If 'bridgeCastTy' returns 'Nothing' for a cast difference it does not cover,
'trTransCo' and 'trRTransCo' emit the unbridged composition and the kernel
rejects the mismatched endpoints (fail closed).
-}

{- | Bridge two translated types that differ only by cast-proof irrelevance.
See Note [Cast-proof bridging].
-}
bridgeCastTy :: Ty -> Ty -> Maybe Co
bridgeCastTy t1 t2
    | t1 == t2 = Just (CoRefl t1)
bridgeCastTy t1 t2
    | not (null cs1) || not (null cs2) = do
        baseCo <- bridgeCastTy base1 base2
        let g1 = chainGRefl base1 cs1
            g2 = chainGRefl base2 cs2
        pure (composeBridges (null cs1) (null cs2) (base1 == base2) g1 baseCo g2)
  where
    (base1, cs1) = stripCastTys t1
    (base2, cs2) = stripCastTys t2
bridgeCastTy t1 t2
    | not (null ss1) || not (null ss2) = do
        baseCo <- bridgeCastTy base1 base2
        let g1 = chainGReflFun base1 ss1
            g2 = chainGReflFun base2 ss2
        pure (composeBridges (null ss1) (null ss2) (base1 == base2) g1 baseCo g2)
  where
    (base1, ss1) = stripFunCastTys t1
    (base2, ss2) = stripFunCastTys t2
bridgeCastTy (TMultMul p1 q1) (TMultMul p2 q2) =
    CoMultMul <$> bridgeCastTy p1 p2 <*> bridgeCastTy q1 q2
bridgeCastTy (TArr ModeP m1 mp1 a1 b1) (TArr ModeP m2 mp2 a2 b2)
    | m1 == m2 = CoArr ModeP m1 <$> bridgeCastTy mp1 mp2 <*> bridgeCastTy a1 a2 <*> bridgeCastTy b1 b2
bridgeCastTy (TPi ModeP vl mp1 a1 b1) (TPi ModeP vr mp2 a2 b2)
    | isJust (sameRetVis vl vr) =
        if mp1 == mp2 && a1 == a2
            then CoPi ModeP vl vr mp1 a1 <$> bridgeCastTy b1 b2
            else do
                cpi <- bridgeCastTy mp1 mp2
                ca <- bridgeCastTy a1 a2
                let b2At1 = instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (shiftCo Zero ca))
                cb <- bridgeCastTy b1 b2At1
                let cPiD = CoPiD ModeP vl vr cpi ca cb
                    b2After = instTm (shiftTy (Succ Zero) b2At1) (ECast (EVar Zero) (CoSym (shiftCo Zero ca)))
                cFix <- bridgeCastTy b2After b2
                pure (if b2After == b2 then cPiD else CoTrans cPiD (CoPi ModeP vr vr mp2 a2 cFix))
bridgeCastTy (TAll ModeP m1 k1 b1) (TAll ModeP m2 k2 b2)
    | m1 == m2 && k1 == k2 = CoAll ModeP m1 k1 <$> bridgeCastTy b1 b2
    | otherwise = do
        cm <- bridgeCastTy m1 m2
        kco <- bridgeCastKind k1 k2
        let b2At1 = case kco of
                KCoRefl _ -> b2
                _ -> instTy (shiftTy (Succ Zero) b2) (castKindVar k2 (KCoSym kco))
        cb <- bridgeCastTy b1 b2At1
        let cAll = CoAllD ModeP cm kco cb
            b2After = adjustAllBody k1 kco b2At1
        cFix <- bridgeCastTy b2After b2
        pure (if b2After == b2 then cAll else CoTrans cAll (CoAll ModeP m2 k2 cFix))
bridgeCastTy (TExists f1 k1 b1) (TExists f2 k2 b2)
    | f1 == f2 && k1 == k2 = CoExists f1 . CoAll ModeP unmatchableTy k1 <$> bridgeCastTy b1 b2
bridgeCastTy (TFam f1 as1) (TFam f2 as2)
    | f1 == f2 && length as1 == length as2 =
        CoFamilyCong f1 <$> zipWithM bridgeCastTy as1 as2
bridgeCastTy (TPro d1 i1 ts1 fs1) (TPro d2 i2 ts2 fs2)
    | d1 == d2 && i1 == i2 && ts1 == ts2 && length fs1 == length fs2 =
        CoPro d1 i1 ts1 <$> zipWithM bridgeCastTy fs1 fs2
bridgeCastTy (TCApp f1 c1) (TCApp f2 c2) =
    CoCApp <$> bridgeCastTy f1 f2 <*> pure c1 <*> pure c2
bridgeCastTy t1@(TApp f1 a1) t2@(TApp f2 a2) = case (tConSpine t1, tConSpine t2) of
    (IsConSpine d1 ts1, IsConSpine d2 ts2)
        | d1 == d2 && length ts1 == length ts2 ->
            CoCon d1 <$> zipWithM bridgeCastTy ts1 ts2
    _ -> CoApp <$> bridgeCastTy f1 f2 <*> bridgeCastTy a1 a2
bridgeCastTy (TTm (ECase q1 s1 r1 alts1)) (TTm (ECase q2 s2 r2 alts2))
    | q1 == q2 && length alts1 == length alts2 = do
        let s1t = reflect s1
            s2t = reflect s2
            a1ts = map reflect alts1
            a2ts = map reflect alts2
        guard
            ( unreflect s1t == s1
                && unreflect s2t == s2
                && and (zipWith (\t e -> unreflect t == e) a1ts alts1)
                && and (zipWith (\t e -> unreflect t == e) a2ts alts2)
            )
        CoCase q1 <$> bridgeCastTy r1 r2 <*> bridgeCastTy s1t s2t <*> zipWithM bridgeCastTy a1ts a2ts
bridgeCastTy (TTm (ECaseR q1 i1 s1 k1 r1 alts1)) (TTm (ECaseR q2 i2 s2 k2 r2 alts2))
    | q1 == q2 && length alts1 == length alts2 = do
        let s1t = reflect s1
            s2t = reflect s2
            a1ts = map reflect alts1
            a2ts = map reflect alts2
        guard
            ( unreflect s1t == s1
                && unreflect s2t == s2
                && and (zipWith (\t e -> unreflect t == e) a1ts alts1)
                && and (zipWith (\t e -> unreflect t == e) a2ts alts2)
            )
        CoCaseR q1 <$> bridgeCastTy i1 i2 <*> pure k1 <*> pure k2 <*> bridgeCastTy r1 r2 <*> bridgeCastTy s1t s2t <*> zipWithM bridgeCastTy a1ts a2ts
bridgeCastTy (TTm e1) (TTm e2)
    | (h1, as1) <- splitCallArgs e1
    , (h2, as2) <- splitCallArgs e2
    , h1 == h2
    , not (null as1)
    , length as1 == length as2 =
        CoCall h1 <$> zipWithM (\x y -> bridgeCastTy (reflect x) (reflect y)) as1 as2
bridgeCastTy _ _ = Nothing

-- | Compose stripped prefix, base, and suffix coercions without redundant 'CoRefl' steps.
composeBridges :: Bool -> Bool -> Bool -> Co -> Co -> Co -> Co
composeBridges True False True _ _ g2 = g2
composeBridges True False False _ baseCo g2 = CoTrans baseCo g2
composeBridges False True True g1 _ _ = CoSym g1
composeBridges False True False g1 baseCo _ = CoTrans (CoSym g1) baseCo
composeBridges False False True g1 _ g2 = CoTrans (CoSym g1) g2
composeBridges False False False g1 baseCo g2 = CoTrans (CoSym g1) (CoTrans baseCo g2)
composeBridges True True _ _ baseCo _ = baseCo

-- | Bridge two translated kinds that differ only by cast-proof irrelevance.
bridgeCastKind :: Kind -> Kind -> Maybe KCo
bridgeCastKind k1 k2
    | k1 == k2 = Just (KCoRefl k1)
bridgeCastKind (KTy a1) (KTy a2) = KCoTy <$> bridgeCastTy a1 a2
bridgeCastKind (KFun m1 a1 b1) (KFun m2 a2 b2) = do
    cm <- bridgeCastTy m1 m2
    ka <- bridgeCastKind a1 a2
    if a1 == a2
        then KCoFunK cm (KCoRefl a1) <$> bridgeCastKind b1 b2
        else do
            let b2At1 = instKind (shiftKind (Succ Zero) b2) (castKindVar a2 (KCoSym ka))
            kb <- bridgeCastKind b1 b2At1
            let kFun = KCoFunK cm ka kb
                b2After = adjustFunBody a1 ka b2At1
            kFix <- bridgeCastKind b2After b2
            pure (if b2After == b2 then kFun else KCoTrans kFun (KCoFunK (CoRefl m2) (KCoRefl a2) kFix))
bridgeCastKind _ _ = Nothing

-- | Strip nested higher-kinded 'TCast' layers, returning base and inner-to-outer kind coercions.
stripFunCastTys :: Ty -> (Ty, [KCo])
stripFunCastTys = go []
  where
    go acc (TCast h kco) = go (kco : acc) h
    go acc t = (t, acc)

-- | Chain 'CoGReflFun' over a list of inner-to-outer kind coercions starting at @base@.
chainGReflFun :: Ty -> [KCo] -> Co
chainGReflFun base [] = CoRefl base
chainGReflFun base [kco] = CoGReflFun base kco
chainGReflFun base (kco : kcos) = CoTrans (CoGReflFun base kco) (chainGReflFun (TCast base kco) kcos)

-- | Whether a GHC type contains a 'R.CastTy' node after expanding synonyms.
hasCastTy :: R.Type -> Bool
hasCastTy t
    | Just t' <- coreView t = hasCastTy t'
hasCastTy R.CastTy{} = True
hasCastTy (R.AppTy f a) = hasCastTy f || hasCastTy a
hasCastTy (R.TyConApp _ ts) = any hasCastTy ts
hasCastTy (R.FunTy _ m mult a b) = hasCastTy m || hasCastTy mult || hasCastTy a || hasCastTy b
hasCastTy (R.ForAllTy m (Bndr b _) body) = hasCastTy m || hasCastTy (varType b) || hasCastTy body
hasCastTy (R.DepFunTy _ b body) = hasCastTy (idType b) || hasCastTy body
hasCastTy (R.DepDictTy b body) = hasCastTy (idType b) || hasCastTy body
hasCastTy (R.ExistsTy _ v body) = hasCastTy (tyVarKind v) || hasCastTy body
hasCastTy (R.TermAppTy _ a) = hasCastTy a
hasCastTy (R.ClassAppTy _ ts d a k) = any hasCastTy (d : a : k : ts)
hasCastTy R.TyVarTy{} = False
hasCastTy R.TermVarTy{} = False
hasCastTy R.LitTy{} = False
hasCastTy R.CoercionTy{} = False

{- | Bridge two GHC types that agree up to cast-proof irrelevance (for
example, the meeting endpoints of 'R.TransCo' after coercion optimisation).
-}
trCastBridge :: [Bnd] -> R.Type -> R.Type -> M (Maybe Co)
trCastBridge env t1 t2
    | not (hasCastTy t1 || hasCastTy t2) = pure Nothing
    | otherwise = do
        res <- tryM $ do
            k1 <- trTy env t1
            k2 <- trTy env t2
            pure $
                if k1 == k2
                    then Nothing
                    else bridgeCastTy k1 k2
        pure (either (const Nothing) id res)

-- | Translate a nominal 'R.TransCo', bridging cast-proof differences at the shared endpoint.
trTransCo :: [Bnd] -> R.Coercion -> R.Coercion -> M Co
trTransCo env c1 c2 = do
    k1 <- trCo env c1
    k2 <- trCo env c2
    let Pair _ mid1 = coercionKind c1
        Pair mid2 _ = coercionKind c2
    br <- trCastBridge env mid1 mid2
    pure $ case br of
        Just b -> CoTrans (CoTrans k1 b) k2
        Nothing -> CoTrans k1 k2

-- | Translate a representational 'R.TransCo', bridging cast-proof differences at the shared endpoint.
trRTransCo :: [Bnd] -> R.Coercion -> R.Coercion -> M RCo
trRTransCo env c1 c2 = do
    k1 <- trRCo env c1
    k2 <- trRCo env c2
    let Pair _ mid1 = coercionKind c1
        Pair mid2 _ = coercionKind c2
    br <- trCastBridge env mid1 mid2
    pure $ case br of
        Just b -> RCoTrans (RCoTrans k1 (RCoSub b)) k2
        Nothing -> RCoTrans k1 k2

-- | Strip nested nominal casts from a value-kinded kernel type, returning base and inner-to-outer coercions.
stripCastTys :: Ty -> (Ty, [Co])
stripCastTys = go []
  where
    go acc (TTm (ECast e c))
        | let r = reflect e
        , unreflect r == e =
            go (c : acc) r
    go acc t = (t, acc)

-- | Chain 'CoGRefl' over a list of inner-to-outer nominal coercions starting at @base@.
chainGRefl :: Ty -> [Co] -> Co
chainGRefl base [] = CoRefl base
chainGRefl base [c] = CoGRefl base c
chainGRefl base (c : cs) = CoTrans (CoGRefl base c) (chainGRefl (TTm (ECast (unreflect base) c)) cs)

-- | Collect the function head and argument spine of nested 'EApp' nodes.
splitCallArgs :: Expr -> (Expr, [Expr])
splitCallArgs = go []
  where
    go acc (EApp f a) = go (a : acc) f
    go acc e = (e, acc)

-- | Whether a 'R.FunCo' relates kernel arrow types ('TArr') on both sides.
isKernelArrCo :: R.FunTyFlag -> R.FunTyFlag -> R.Coercion -> Bool
isKernelArrCo af1 af2 c =
    let Pair l r = coercionKind c
     in isKernelArrFlag af1 l && isKernelArrFlag af2 r

-- | Syntactically reflexive nominal coercion with no nested kind coercion.
isStrictReflNomCo :: R.Coercion -> Bool
isStrictReflNomCo (R.Refl _) = True
isStrictReflNomCo (R.GRefl R.Nominal _ R.MRefl) = True
isStrictReflNomCo _ = False

-- | Check that a multiplicity type is well-kinded, well-scoped, and cast-free.
isValidMultTy :: [Bnd] -> R.Type -> Bool
isValidMultTy env w = case coreFullView w of
    ty | isOneTy ty || isManyTy ty -> True
    R.TyVarTy tv ->
        not (isCoVar tv)
            && isMultiplicityTy (tyVarKind tv)
            && isJust (indexOf tv env)
    R.TyConApp tc [p, q]
        | tc `hasKey` multMulTyConKey ->
            isValidMultTy env p && isValidMultTy env q
    _ -> False

{- | Check the shape of a compiler-generated @SubMultProv@ arrow coercion:
two @FTF_T_T@ arrows that differ only by relaxing @One@ to a well-scoped
multiplicity (see @mkSubMultFunCo@ in GHC).
-}
isValidSubMultArrow :: [Bnd] -> R.Type -> R.Type -> Bool
isValidSubMultArrow env l r
    | R.FunTy R.FTF_T_T lm lmult la lb <- coreFullView l
    , R.FunTy R.FTF_T_T rm rmult ra rb <- coreFullView r
    , isOneTy lmult
    , isValidMultTy env rmult
    , lm `eqType` rm && la `eqType` ra && lb `eqType` rb =
        True
    | otherwise = False

-- | Whether a GHC coercion contains any directed @SubMultProv@ node.
coHasSubMultProv :: R.Coercion -> Bool
coHasSubMultProv = \case
    R.Refl _ -> False
    R.GRefl _ _ mco -> mcoHasSubMult mco
    R.TyConAppCo _ _ cos -> any coHasSubMultProv cos
    R.AppCo c1 c2 -> coHasSubMultProv c1 || coHasSubMultProv c2
    R.TermAppCo _ c -> coHasSubMultProv c
    R.ForAllCo _ _ _ ma kindCo body -> coHasSubMultProv ma || mcoHasSubMult kindCo || coHasSubMultProv body
    R.FunCo _ _ _ ma mult cArg cRes -> any coHasSubMultProv [ma, mult, cArg, cRes]
    R.DepFunCo _ _ _ dom body -> mcoHasSubMult dom || coHasSubMultProv body
    R.CoVarCo _ -> False
    R.HoleCo _ -> False
    R.AxiomCo _ cos -> any coHasSubMultProv cos
    R.UnivCo{R.uco_prov = R.SubMultProv} -> True
    R.UnivCo{} -> False
    R.SymCo c -> coHasSubMultProv c
    R.TransCo c1 c2 -> coHasSubMultProv c1 || coHasSubMultProv c2
    R.SelCo _ c -> coHasSubMultProv c
    R.LRCo _ c -> coHasSubMultProv c
    R.InstCo c arg -> coHasSubMultProv c || coHasSubMultProv arg
    R.KindCo c -> coHasSubMultProv c
    R.SubCo c -> coHasSubMultProv c
  where
    mcoHasSubMult R.MRefl = False
    mcoHasSubMult (R.MCo c) = coHasSubMultProv c

{- | Translate a directed GHC coercion into a non-symmetric kernel 'SubMultCo'.
@pos == True@ produces @lhs <: rhs@; @pos == False@ produces @rhs <: lhs@
(used only under contravariant arrow domains). Any inverted @SymCo SubMultProv@
at positive polarity fails closed.
-}
trSubMultCo :: [Bnd] -> Bool -> R.Coercion -> M SubMultCo
trSubMultCo env pos co = inTypeContext (go env pos co)
  where
    go curEnv p c = case c of
        R.Refl t -> SMCoRefl <$> trTy curEnv t
        R.GRefl _ t R.MRefl -> SMCoRefl <$> trTy curEnv t
        R.SubCo inner -> go curEnv p inner
        R.SymCo inner -> go curEnv (not p) inner
        R.TransCo c1 c2 ->
            if p
                then SMCoTrans <$> go curEnv True c1 <*> go curEnv True c2
                else SMCoTrans <$> go curEnv False c2 <*> go curEnv False c1
        R.UnivCo{R.uco_prov = R.SubMultProv, R.uco_role = role, R.uco_deps = R.NoUnivCoDeps, R.uco_lty = l, R.uco_rty = r}
            | p
            , role == R.Nominal || role == R.Representational
            , isValidSubMultArrow curEnv l r
            , R.FunTy laf lm _ la lb <- coreFullView l
            , R.FunTy raf _ rmult _ _ <- coreFullView r
            , laf == raf
            , laf == R.FTF_T_T || laf == R.FTF_Logical ->
                SMCoOne (trTermMode (Var.funTyTermMode laf)) <$> trMatchFlag curEnv lm <*> trMultTy curEnv rmult <*> trLiftedTy curEnv la <*> trTy curEnv lb
        R.FunCo _ af1 af2 ma mult cArg cRes
            | isKernelArrCo af1 af2 cArg -> do
                checkFunCoFlags af1 af2 cArg cRes
                let tm = trTermMode (Var.funTyTermMode af1)
                flag <- trMatchFlagCo curEnv ma
                mRelax <- subMultRelaxTarget curEnv p mult
                case mRelax of
                    Just w -> do
                        let Pair argL argR = coercionKind cArg
                            Pair resL resR = coercionKind cRes
                            (aSrc, bSrc) = if p then (argL, resL) else (argR, resR)
                        aTy <- trLiftedTy curEnv aSrc
                        bTy <- trTy curEnv bSrc
                        scArg <- go curEnv (not p) cArg
                        scRes <- go curEnv p cRes
                        pure (SMCoTrans (SMCoOne tm flag w aTy bTy) (SMCoArr tm flag w scArg scRes))
                    Nothing -> do
                        cpi <- trMultCo curEnv mult
                        case cpi of
                            CoRefl mp ->
                                SMCoArr tm flag mp <$> go curEnv (not p) cArg <*> go curEnv p cRes
                            _ -> failM ("unsupported sub-multiplicity coercion: " ++ pp c)
        R.ForAllCo tv fl1 fl2 ma R.MRefl bodyCo
            | not (isCoVar tv)
            , Var.forAllTermMode fl1 == Var.forAllTermMode fl2 -> do
                cm <- trCo curEnv ma
                case cm of
                    CoRefl flag -> do
                        k <- trKind curEnv (tyVarKind tv)
                        SMCoAll (trTermMode (Var.forAllTermMode fl1)) flag k <$> go (BVar tv : curEnv) p bodyCo
                    _ -> failM ("unsupported sub-multiplicity coercion: " ++ pp c)
        R.DepFunCo vl vr b R.MRefl bodyCo
            | Var.eqDepFunVis vl vr && Var.depFunTermMode vl == Var.depFunTermMode vr -> do
                checkRetBinder b bodyCo
                mp <- trMultTy curEnv (Var.idMult b)
                a <- trLiftedTy curEnv (idType b)
                SMCoPi (trTermMode (Var.depFunTermMode vl)) (trRetVis vl) mp a <$> go (BVar b : curEnv) p bodyCo
        _ -> failM ("unsupported sub-multiplicity coercion: " ++ pp c)

    subMultRelaxTarget :: [Bnd] -> Bool -> R.Coercion -> M (Maybe Ty)
    subMultRelaxTarget curEnv p c = case c of
        R.SubCo inner -> subMultRelaxTarget curEnv p inner
        R.SymCo inner -> subMultRelaxTarget curEnv (not p) inner
        R.UnivCo{R.uco_prov = R.SubMultProv, R.uco_deps = R.NoUnivCoDeps, R.uco_role = role, R.uco_lty = l, R.uco_rty = r}
            | role == R.Nominal || role == R.Representational ->
                let (src, dst) = if p then (l, r) else (r, l)
                 in if isOneTy src && isValidMultTy curEnv dst
                        then Just <$> trMultTy curEnv dst
                        else failM ("unsupported sub-multiplicity coercion: " ++ pp c)
        R.UnivCo{R.uco_prov = R.SubMultProv} ->
            failM ("unsupported sub-multiplicity coercion: " ++ pp c)
        _ -> pure Nothing

-- | Split a @Core.Cast@ coercion that contains @SubMultProv@ into checked equational casts and directed 'ESubMult' steps.
trDirectedCast :: [Bnd] -> Expr -> R.Coercion -> M Expr
trDirectedCast env e co = case co of
    R.SubCo c -> trDirectedCast env e c
    R.SymCo c | Just pushed <- pushSymCo c -> trDirectedCast env e pushed
    R.TransCo c1 c2 -> do
        e1 <- trDirectedCast env e c1
        let Pair _ mid1 = coercionKind c1
            Pair mid2 _ = coercionKind c2
        br <- trCastBridge env mid1 mid2
        let e1' = maybe e1 (ECast e1) br
        trDirectedCast env e1' c2
    _
        | not (coHasSubMultProv co) -> case coercionRole co of
            R.Nominal -> ECast e <$> trCo env co
            R.Representational -> ECastR e <$> trRCo env co
            R.Phantom -> failM ("phantom cast on expression: " ++ pp co)
        | otherwise -> do
            direct <- tryM (trSubMultCo env True co)
            case direct of
                Right smc -> pure (ESubMult e smc)
                Left err -> case splitDirectedCo co of
                    Just (c1, c2)
                        | coHasSubMultProv c1 && not (coHasSubMultProv c2) -> do
                            smc <- trSubMultCo env True c1
                            applyEqCo (ESubMult e smc) c2
                        | not (coHasSubMultProv c1) && coHasSubMultProv c2 -> do
                            e1 <- applyEqCo e c1
                            let Pair _ mid1 = coercionKind c1
                                Pair mid2 _ = coercionKind c2
                            br <- trCastBridge env mid1 mid2
                            ESubMult (maybe e1 (ECast e1) br) <$> trSubMultCo env True c2
                    _ -> failM err
  where
    applyEqCo :: Expr -> R.Coercion -> M Expr
    applyEqCo ex c = case coercionRole c of
        R.Nominal -> ECast ex <$> trCo env c
        R.Representational -> ECastR ex <$> trRCo env c
        R.Phantom -> failM ("phantom cast on expression: " ++ pp c)
    pushSymCo :: R.Coercion -> Maybe R.Coercion
    pushSymCo c = case c of
        R.SymCo inner -> Just inner
        R.SubCo inner -> Just (R.SubCo (R.SymCo inner))
        R.ForAllCo tv v1 v2 ma R.MRefl body ->
            Just (R.ForAllCo tv v2 v1 (R.SymCo ma) R.MRefl (R.SymCo body))
        R.FunCo r af1 af2 ma mult cArg cRes ->
            Just (R.FunCo r af2 af1 (R.SymCo ma) (R.SymCo mult) (R.SymCo cArg) (R.SymCo cRes))
        R.TransCo c1 c2 -> Just (R.TransCo (R.SymCo c2) (R.SymCo c1))
        _ -> Nothing

    splitDirectedCo :: R.Coercion -> Maybe (R.Coercion, R.Coercion)
    splitDirectedCo c = case c of
        R.SubCo inner -> do
            (c1, c2) <- splitDirectedCo inner
            pure (R.SubCo c1, R.SubCo c2)
        R.SymCo inner -> pushSymCo inner >>= splitDirectedCo
        R.TransCo c1 c2
            | coHasSubMultProv c1 /= coHasSubMultProv c2 -> Just (c1, c2)
        R.ForAllCo tv vis1 vis2 ma R.MRefl bodyCo
            | not (coHasSubMultProv ma)
            , coHasSubMultProv bodyCo -> do
                (b1, b2) <- splitDirectedCo bodyCo
                let Pair maL maR = coercionKind ma
                if coHasSubMultProv b1
                    then
                        pure
                            ( R.ForAllCo tv vis1 vis1 (R.Refl maL) R.MRefl b1
                            , R.ForAllCo tv vis1 vis2 ma R.MRefl b2
                            )
                    else
                        pure
                            ( R.ForAllCo tv vis1 vis2 ma R.MRefl b1
                            , R.ForAllCo tv vis2 vis2 (R.Refl maR) R.MRefl b2
                            )
        R.FunCo role af1 af2 ma mult cArg cRes
            | isKernelArrCo af1 af2 cArg
            , not (coHasSubMultProv ma) -> do
                let Pair argL argR = coercionKind cArg
                    Pair resL resR = coercionKind cRes
                    Pair maL _ = coercionKind ma
                    Pair multL multR = coercionKind mult
                    mkR t = if role == R.Nominal then R.Refl t else R.GRefl R.Representational t R.MRefl
                    (m1, m2) =
                        if coHasSubMultProv mult
                            then (mult, R.Refl multR)
                            else (R.Refl multL, mult)
                    (a1, a2) =
                        if coHasSubMultProv cArg
                            then maybe (cArg, mkR argR) id (splitDirectedCo cArg)
                            else (mkR argL, cArg)
                    (r1, r2) =
                        if coHasSubMultProv cRes
                            then maybe (cRes, mkR resR) id (splitDirectedCo cRes)
                            else (mkR resL, cRes)
                pure
                    ( R.FunCo role af1 af1 (R.Refl maL) m1 a1 r1
                    , R.FunCo role af1 af2 ma m2 a2 r2
                    )
        _ -> Nothing

-- | Synthesize a checked kernel 'SubMultCo' witnessing @t1 <: t2@ when they differ only by covariant/contravariant @One <: w@.
bridgeSubMultTy :: Ty -> Ty -> Maybe SubMultCo
bridgeSubMultTy t1 t2
    | t1 == t2 = Just (SMCoRefl t1)
bridgeSubMultTy (TArr tm1 mf1 mp1 a1 b1) (TArr tm2 mf2 mp2 a2 b2)
    | tm1 == tm2 && mf1 == mf2 =
        if mp1 == mp2
            then SMCoArr tm1 mf1 mp1 <$> bridgeSubMultTy a2 a1 <*> bridgeSubMultTy b1 b2
            else case mp1 of
                TMultOne -> do
                    let step1 = SMCoOne tm1 mf1 mp2 a1 b1
                    if a1 == a2 && b1 == b2
                        then Just step1
                        else do
                            step2 <- SMCoArr tm1 mf1 mp2 <$> bridgeSubMultTy a2 a1 <*> bridgeSubMultTy b1 b2
                            Just (SMCoTrans step1 step2)
                _ -> Nothing
bridgeSubMultTy (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2)
    | tm1 == tm2 && mf1 == mf2 && k1 == k2 = SMCoAll tm1 mf1 k1 <$> bridgeSubMultTy b1 b2
bridgeSubMultTy (TPi tm1 v1 mp1 a1 b1) (TPi tm2 v2 mp2 a2 b2)
    | tm1 == tm2 && isJust (sameRetVis v1 v2) && mp1 == mp2 && a1 == a2 =
        SMCoPi tm1 v1 mp1 a1 <$> bridgeSubMultTy b1 b2
bridgeSubMultTy _ _ = Nothing

{- | Insert a checked 'ESubMult' witness when GHC omits an explicit @SubMultProv@
cast (permitted when @-dlinear-core-lint@ is off) and @fromGhc <: toGhc@ holds.
-}
coerceSubMult :: [Bnd] -> R.Type -> R.Type -> Expr -> M Expr
coerceSubMult env fromGhc toGhc e
    | fromGhc `eqType` toGhc = pure e
    | not (fromGhc `eqTypeIgnoringMultiplicity` toGhc) = pure e
    | otherwise = do
        t1 <- trTy env fromGhc
        t2 <- trTy env toGhc
        if t1 == t2
            then pure e
            else case bridgeSubMultTy t1 t2 of
                Just smc -> pure (ESubMult e smc)
                Nothing ->
                    failM ("unjustified multiplicity change: " ++ pp fromGhc ++ " -> " ++ pp toGhc)

-- | Check that 'R.FunCo' arrow flags match the argument and result kinds (as Core Lint does).
checkFunCoFlags :: R.FunTyFlag -> R.FunTyFlag -> R.Coercion -> R.Coercion -> M ()
checkFunCoFlags af1 af2 cArg cRes = do
    let Pair lt1 rt1 = coercionKind cArg
        Pair lt2 rt2 = coercionKind cRes
    unless
        ( all (isTYPEorCONSTRAINT . typeKind) [lt1, rt1, lt2, rt2]
            && chooseFunTyFlag lt1 lt2 == Var.funTyShape af1
            && chooseFunTyFlag rt1 rt2 == Var.funTyShape af2
            && Var.funTyTermMode af1 == Var.funTyTermMode af2
        )
        $ failM "FunCo arrow flags or termination modes disagree with argument and result kinds"

-- | Distribute an outer 'R.AppCo' through nested 'R.TransCo' and 'R.SymCo' layers.
distAppCo :: R.Coercion -> R.Coercion -> R.Coercion
distAppCo (R.TransCo a b) c2 =
    let Pair l _ = coercionKind c2
     in R.TransCo (distAppCo a (R.Refl l)) (distAppCo b c2)
distAppCo (R.SymCo c) c2 = R.SymCo (distAppCo c (R.SymCo c2))
distAppCo (R.AppCo a b) c2 = case distAppCo a b of
    R.TransCo x y -> distAppCo (R.TransCo x y) c2
    R.SymCo x -> R.SymCo (distAppCo x (R.SymCo c2))
    ab -> R.AppCo ab c2
distAppCo c1 c2 = R.AppCo c1 c2

-- | Translate a representational coercion (or lift a nominal coercion via 'RCoSub').
trRCo :: [Bnd] -> R.Coercion -> M RCo
trRCo env co = inTypeContext (trRCo' env co)

trRCo' :: [Bnd] -> R.Coercion -> M RCo
trRCo' env (R.Refl t) = RCoRefl <$> trTy env t
trRCo' env (R.GRefl _ t R.MRefl) = RCoRefl <$> trTy env t
trRCo' env (R.GRefl R.Representational t (R.MCo kco))
    | coercionRole kco == R.Nominal = RCoSub <$> trCo env (R.GRefl R.Nominal t (R.MCo kco))
trRCo' env co
    | coercionRole co == R.Nominal = RCoSub <$> trCo env co
trRCo' env co = case co of
    R.CoVarCo v | Just (R.Representational, l, r) <- getEqPredTys_maybe (varType v) -> do
        unless (isLiftedTypeKind (typeKind l) && isLiftedTypeKind (typeKind r)) $
            failM ("representational assumption requires lifted endpoints: " ++ pp v)
        case indexOf v env of
            Just i -> pure (RCoVar (nat i))
            Nothing -> failM ("free representational coercion variable: " ++ pp v)
    R.SubCo c -> RCoSub <$> trCo env c
    R.SymCo c -> RCoSym <$> trRCo env c
    R.TransCo c1 c2 -> trRTransCo env c1 c2
    R.FunCo R.Representational af1 af2 ma mult cArg cRes
        | isKernelArrCo af1 af2 cArg -> do
            checkFunCoFlags af1 af2 cArg cRes
            let tm = trTermMode (Var.funTyTermMode af1)
            flag <- trMatchFlagCo env ma
            cpi <- trMultCo env mult
            rArg <- trRCo env cArg
            rRes <- trRCo env cRes
            pure $ case (cpi, rArg, rRes) of
                (CoRefl mp, RCoRefl a, RCoRefl b) -> RCoRefl (TArr tm flag mp a b)
                _ -> RCoArr tm flag cpi rArg rRes
        | (af1 == R.FTF_C_T || af1 == R.FTF_C_C)
        , (af2 == R.FTF_C_T || af2 == R.FTF_C_C)
        , Size.isSizePredTy (let Pair l _ = coercionKind cArg in l) -> do
            _ <- trMultCo env mult
            flag <- trMatchFlagCo env ma
            unless (flag == unmatchableTy) $ failM ("matchable size constraint arrow coercion: " ++ pp co)
            nArg <- trSizePredNomCo env cArg
            rRes <- trRCo env cRes
            pure $ case (nArg, rRes) of
                (CoRefl p, RCoRefl b) -> RCoRefl (TSizeArr p b)
                _ -> RCoSizeArr nArg rRes
    R.ForAllCo tv fl1 fl2 ma kindCo bodyCo
        | not (isCoVar tv) -> do
            unless (coercionRole bodyCo == R.Representational) $
                failM ("non-representational body in representational ForAllCo: " ++ pp co)
            unless (Var.forAllTermMode fl1 == Var.forAllTermMode fl2) $
                failM ("incompatible termination modes in representational ForAllCo: " ++ pp co)
            let tm = trTermMode (Var.forAllTermMode fl1)
            cm <- trCo env ma
            kco <- trMKindCo env (tyVarKind tv) kindCo
            body <- trRCo (BVar tv : env) bodyCo
            case (cm, kco) of
                (CoRefl flag, KCoRefl k) ->
                    pure $ case body of
                        RCoRefl b -> RCoRefl (TAll tm flag k b)
                        _ -> RCoAll tm flag k body
                _ -> do
                    let Pair _ target = coercionKind co
                        Pair _ m2Ghc = coercionKind ma
                        Pair _ b2Ghc = coercionKind bodyCo
                    m2 <- trMatchFlag env m2Ghc
                    k1 <- trKind env (tyVarKind tv)
                    k2 <- case kindCo of
                        R.MRefl -> pure k1
                        R.MCo kc -> trKind env (let Pair _ kr = coercionKind kc in kr)
                    b2 <- trLiftedTy (BVar tv : env) b2Ghc
                    expected <- trLiftedTy env target
                    let raw = RCoAllD tm cm kco body
                        rawR = TAll tm m2 k2 (adjustAllBody k1 kco b2)
                    if rawR == expected
                        then pure raw
                        else case bridgeCastTy rawR expected of
                            Just br -> pure (RCoTrans raw (RCoSub br))
                            Nothing -> failM ("unsupported simplification of representational ForAllCo endpoint: " ++ pp co)
    R.DepFunCo vl vr b dom body -> do
        checkRetBinder b body
        unless (Var.depFunTermMode vl == Var.depFunTermMode vr && coercionRole body == R.Representational) $
            failM ("incompatible representational retained function mode or role: " ++ pp co)
        let tm = trTermMode (Var.depFunTermMode vl)
        mp <- trMultTy env (Var.idMult b)
        r <- trRCo (BVar b : env) body
        case dom of
            R.MRefl -> RCoPi tm (trRetVis vl) (trRetVis vr) mp <$> trLiftedTy env (idType b) <*> pure r
            R.MCo d -> do
                (domain, bridge) <- trRetDomain env vr b d body co
                let raw = RCoPiD tm (trRetVis vl) (trRetVis vr) (CoRefl mp) domain r
                pure (maybe raw (RCoTrans raw . RCoSub) bridge)
    R.TyConAppCo R.Representational tc [] | Just t0 <- matchBuiltinTy tc -> pure (RCoRefl t0)
    R.TyConAppCo R.Representational tc [c1, c2] | tc `hasKey` multMulTyConKey -> RCoSub <$> (CoMultMul <$> trMultCo env c1 <*> trMultCo env c2)
    R.TyConAppCo R.Representational tc cos | Size.isSizePrimTyCon tc -> RCoSub <$> trCo env (R.TyConAppCo R.Nominal tc cos)
    R.TyConAppCo R.Representational tc cos | isJust (lambdaFamily tc) -> RCoSub <$> trCo env (R.TyConAppCo R.Nominal tc cos)
    R.TyConAppCo R.Representational tc cos | isTypeFamilyTyCon tc -> RCoSub <$> trFamilyCong env tc cos
    R.TyConAppCo R.Representational tc cos
        | Nothing <- isPromotedDataCon_maybe tc
        , isAlgTyCon tc
        , not (isNewTyCon tc || isCoinductiveTyCon tc)
        , not (null cos)
        , length cos == length (tyConTyVars tc)
        , tyConRoles tc == replicate (length cos) R.Nominal
        , all ((== R.Nominal) . coercionRole) cos ->
            -- See Note [Lifting declared nominal constructor roles].
            RCoSub <$> trCo env (R.TyConAppCo R.Nominal tc cos)
    R.TyConAppCo R.Representational tc cos
        | Nothing <- isPromotedDataCon_maybe tc -> do
            supportedTyCon tc
            unless (length cos <= length (tyConTyVars tc)) $
                failM ("over-saturated representational type constructor coercion: " ++ pp co)
            mask <- maskOfCos tc cos
            (d, declSlots) <- tyConInfoMasked tc mask
            let valCos = unmasked mask cos
                roles = unmasked mask (tyConRoles tc)
            unless (length valCos <= length roles) $ failM ("tycon role arity mismatch: " ++ pp co)
            slotRArgs <- reflSlotRArgs env d declSlots
            valRArgs <- zipWithM (trRArg env) roles valCos
            pure (RCoCon (nat d) (slotRArgs ++ valRArgs))
    R.AxiomCo rule cs
        | Just flag <- existsRuleFlag R.Representational rule -> do
            scoped <- existsPremise R.Representational flag rule cs
            RCoExists (trExistsFlag flag) <$> trRCo env scoped
    R.AxiomCo (UnbranchedAxiom ax) cos
        | let tc = co_ax_tc ax
        , isNewTyCon tc ->
            trNewAx env co False tc cos
    R.AppCo c1 c2 -> case distAppCo c1 c2 of
        R.TransCo a b -> trRTransCo env a b
        R.SymCo c -> RCoSym <$> trRCo env c
        co' -> case collectNewAx co' of
            Just (isSym, tc, args) -> trNewAx env co isSym tc args
            Nothing
                | coercionRole c2 == R.Nominal -> do
                    r1 <- trRCo env c1
                    c2' <- trCo env c2
                    if isTypeRetGhcKind (typeKind (let Pair l1 _ = coercionKind c1 in l1))
                        then pure $ case (r1, c2') of
                            (RCoRefl f, CoRefl a) -> RCoRefl (TApp f a)
                            _ -> RCoApp r1 c2'
                        else case (r1, c2') of
                            (RCoRefl _, CoRefl _) -> do
                                let Pair l r = coercionKind co
                                u1 <- trTy env l
                                u2 <- trTy env r
                                if u1 == u2
                                    then pure (RCoRefl u1)
                                    else failM ("unsupported representational coercion: " ++ pp co)
                            _ -> failM ("unsupported representational coercion: " ++ pp co)
                | otherwise -> failM ("unsupported representational coercion: " ++ pp co)
    R.InstCo c argCo
        | Just cNom <- unSubNomCo c ->
            RCoSub <$> trCo env (R.InstCo cNom argCo)
        | isStrictReflNomCo argCo -> do
            let Pair l _ = coercionKind argCo
            RCoInst <$> trRCo env c <*> trTy env l
    R.SelCo (R.SelTyCon 1 R.Representational) c
        | Pair l r <- coercionKind c
        , Just _ <- liftedSoloField l
        , Just _ <- liftedSoloField r -> RCoSoloField <$> trRCo env c
    R.SelCo (R.SelFun R.SelArg) c -> RCoFunDom <$> trRCo env c
    R.SelCo (R.SelFun R.SelRes) c
        | isSizeArrTy (let Pair l _ = coercionKind c in l) -> RCoSizeArrCod <$> trRCo env c
        | otherwise -> RCoCod <$> trRCo env c
    _ -> failM ("unsupported representational coercion: " ++ pp co)

{- Note [Lifting declared nominal constructor roles]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC role annotations can require more evidence than the kernel's least
sound roles. For example, an unused nominal index of a datatype has the
least role 'RPhant'. 'RCoCon' requires its arguments at those least roles.

For a saturated datatype application with declared nominal roles and
actual nominal proofs, use nominal constructor congruence and lift the
result. The ordinary nominal path checks the kind mask and leading
slots. Every native argument proof keeps its nominal role. Applications
with mixed roles continue through representational congruence.
-}

-- | Translate one argument coercion of a representational 'TyConAppCo' or newtype axiom at its GHC role.
trRArg :: [Bnd] -> R.Role -> R.Coercion -> M RArg
trRArg env role c = case role of
    R.Nominal -> RANom <$> trCo env c
    R.Representational -> RARep <$> trRCo env c
    R.Phantom -> do
        let Pair l r = coercionKind c
        RAPhant <$> trTy env l <*> trTy env r

-- | Collect an eta-reduced newtype axiom applied through 'R.AppCo' and 'R.SymCo'.
collectNewAx :: R.Coercion -> Maybe (Bool, TyCon, [R.Coercion])
collectNewAx = go False []
  where
    go sym acc (R.SymCo c) = go (not sym) (map R.SymCo acc) c
    go sym acc (R.AppCo c arg) = go sym (arg : acc) c
    go sym acc (R.AxiomCo (UnbranchedAxiom ax) cos)
        | let tc = co_ax_tc ax
        , isNewTyCon tc =
            Just (sym, tc, cos ++ acc)
    go _ _ _ = Nothing

-- | Translate a saturated newtype axiom application (possibly with non-reflexive arguments).
trNewAx :: [Bnd] -> R.Coercion -> Bool -> TyCon -> [R.Coercion] -> M RCo
trNewAx env whole isSym tc args = do
    supportedTyCon tc
    unless (length args == length (tyConTyVars tc)) $
        failM ("unsaturated newtype axiom: " ++ pp whole)
    mask <- maskOfCos tc args
    let roles = unmasked mask (tyConRoles tc)
        valArgs = unmasked mask args
    unless (length roles == length valArgs) $
        failM ("unsaturated newtype axiom: " ++ pp whole)
    (d, declSlots) <- tyConInfoMasked tc mask
    slotTys <- mapM (slotArgIn env) declSlots
    rco <-
        if all isReflCo valArgs
            then do
                ls <- mapM (trTy env . (\(Pair l _) -> l) . coercionKind) valArgs
                pure (RCoNew (nat d) (slotTys ++ ls))
            else do
                slotRArgs <- reflSlotRArgs env d declSlots
                rargs <- zipWithM (trRArg env) roles valArgs
                rs <- mapM (trTy env . (\(Pair _ r) -> r) . coercionKind) valArgs
                pure (RCoTrans (RCoCon (nat d) (slotRArgs ++ rargs)) (RCoNew (nat d) (slotTys ++ rs)))
    pure (if isSym then RCoSym rco else rco)

-- | Split a curried coercion over a 'R.TermAppCo', a reflexive 'R.TermAppTy', or a reflexive term-level function variable.
collectTermAppCo :: R.Coercion -> [R.Coercion] -> Maybe (Either Id R.Type, [R.Coercion])
collectTermAppCo c acc = case c of
    R.TermAppCo f arg -> Just (Left f, arg : acc)
    R.AppCo c1 c2 -> collectTermAppCo c1 (c2 : acc)
    R.Refl t | isTermApp t || not (isTypeRetGhcKind (typeKind t)) -> Just (Right t, acc)
    R.GRefl R.Nominal t R.MRefl | isTermApp t || not (isTypeRetGhcKind (typeKind t)) -> Just (Right t, acc)
    _ -> Nothing

-- | Translate a 'R.TermAppCo' or curried 'R.AppCo' into 'CoCall'.
trTermAppCo :: [Bnd] -> R.Coercion -> Either Id R.Type -> [R.Coercion] -> M Co
trTermAppCo env whole hd args
    | any isReflTypeArg args = failM ("a reflexive Type-kinded argument of a function coercion: " ++ pp whole)
    | otherwise = inTypeContext $ do
        f <- either (tyIdRef env) (tyExpr env) hd
        CoCall f <$> mapM (trCo env) args

{- | Translate a nominal coercion over a source-table function @T:f cos@ into
'CoCall', applying any leading reflexive @forall@ type arguments via 'ETApp'.
-}
trCallCo :: [Bnd] -> R.Coercion -> Id -> [R.Coercion] -> M Co
trCallCo env whole f cos = do
    f' <- varRef env f
    go (idType f) f' cos
  where
    go fTy acc (c : rest)
        | Just fTy' <- coreView fTy = go fTy' acc (c : rest)
        | R.ForAllTy _ (Bndr tv _) body <- fTy = do
            unless (isReflCo c) $
                failM ("non-reflexive type argument of a function coercion: " ++ pp whole)
            let Pair l _ = coercionKind c
            t' <- trTy env l
            let body' = TySubst.substTy (TySubst.extendTvSubst TySubst.emptySubst tv l) body
            go body' (ETApp acc t') rest
    go _ acc rest
        | any isReflTypeArg rest = failM ("a reflexive Type-kinded argument of a function coercion: " ++ pp whole)
        | otherwise = CoCall acc <$> mapM (trCo env) rest

-- | A reflexive coercion at kind @Type@: no kernel coercion argument form.
isReflTypeArg :: R.Coercion -> Bool
isReflTypeArg c = isReflCo c && isLiftedTypeKind (typeKind (let Pair l _ = coercionKind c in l))

{- | Whether a lambda binder is retained: GHC gives the lambda a
'R.DepFunTy' type exactly when the binder occurs in the type of the body
('GHC.Core.Utils.mkLamType'). See Note [The dependent Core subset of the
importer].
-}
isRetained :: Id -> Core.CoreExpr -> Bool
isRetained b body = b `elemVarSet` tyCoVarsOfType (exprType body)

-- | Match the exact wired-in primitive constructor.
primitiveType :: TyCon -> Maybe PrimTy
primitiveType tc
    | tc == intPrimTyCon = Just PInt
    | tc == charPrimTyCon = Just PChar
    | tc == wordPrimTyCon = Just PWord
    | tc == floatPrimTyCon = Just PFloat
    | tc == doublePrimTyCon = Just PDouble
    | tc == byteArrayPrimTyCon = Just PByteArray
    | otherwise = Nothing

-- | Recognize the Core encoding of an unboxed literal used as a type index.
literalIndex :: R.Type -> Maybe (M PrimLit)
literalIndex (R.LitTy (R.WordPrimTyLit n)) = Just (trLiteral (LitNumber LitNumWord n))
literalIndex (R.LitTy (R.IntPrimTyLit n)) = Just (trLiteral (LitNumber LitNumInt n))
literalIndex (R.LitTy (R.BigNatPrimTyLit n)) = Just (trLiteral (LitNumber LitNumBigNat n))
literalIndex (R.LitTy (R.FloatPrimTyLit bits)) = Just (pure (floatBits bits))
literalIndex (R.LitTy (R.DoublePrimTyLit bits)) = Just (pure (doubleBits bits))
literalIndex (R.TyConApp tc [arg])
    | tc == charPrimLitTyCon, R.LitTy (R.CharTyLit c) <- coreFullView arg = Just (pure (charLit c))
literalIndex _ = Nothing

-- | Translate the primitive values shared by literals and case keys.
trLiteral :: Literal -> M PrimLit
trLiteral (LitNumber LitNumInt n) = do
    bounds <- M (\st -> Right (stLiteralBounds st, st))
    unless (minSigned bounds <= n && n <= maxSigned bounds) $ failM ("Int# literal outside target range: " ++ show n)
    pure (intLit n)
trLiteral (LitNumber LitNumWord n) = do
    bounds <- M (\st -> Right (stLiteralBounds st, st))
    unless (0 <= n && n <= maxUnsigned bounds) $ failM ("Word# literal outside target range: " ++ show n)
    pure (wordLit (fromInteger n))
trLiteral (LitNumber LitNumBigNat n)
    | n >= 0 = pure (bigNatLit (fromInteger n))
    | otherwise = failM "negative BigNat# literal"
trLiteral (LitChar c) = pure (charLit c)
trLiteral (LitFloating LitFloat f) = pure (floatBits (castFloatToWord32 (litFloatingToHostFloat f)))
trLiteral (LitFloating LitDouble f) = pure (doubleBits (castDoubleToWord64 (litFloatingToHostDouble f)))
trLiteral l = failM ("literal: " ++ pp l)

{- | Translate a strict literal case. Every alternative binds the whole case Id.
GHC gives a literal alternative no additional pattern variables.
-}
trCaseLit :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> PrimTy -> M Expr
trCaseLit env scrut binder result alts p = do
    unless (eqType (idType binder) (exprType scrut)) $
        failM "literal case binder has a different type from its scrutinee"
    let (fallback, cases) = case alts of
            Core.Alt Core.DEFAULT [] rhs : rest -> (Just rhs, rest)
            _ -> (Nothing, alts)
    pairs <- forM cases $ \alt -> case alt of
        Core.Alt (Core.LitAlt l) [] rhs -> do
            key <- trLiteral l
            pure (key, rhs)
        _ -> failM "unexpected constructor or pattern binder in a literal case"
    -- GHC.Core.Lint rejects this shape: "Scrutinising floating-point
    -- expression with literal pattern in case analysis (see #9238)".
    -- See Note [Case expression invariants] item (5) in GHC.Core.
    let isFloating = case p of
            PFloat -> True
            PDouble -> True
            _ -> False
    when (isFloating && not (null pairs)) $
        failM "floating-point scrutinee with literal alternatives (GHC.Core.Lint, #9238)"
    let (keys, rhss) = unzip pairs
    unless (validKeys p keys) $ failM "literal case keys must have the scrutinee type and increase strictly"
    e <- trExpr env scrut
    def <- case fallback of
        Just rhs -> pure rhs
        Nothing -> do
            bounds <- M (\st -> Right (stLiteralBounds st, st))
            let covers n = genericLength keys == n
                covered = case e of
                    ELit l -> l `elem` keys
                    _ -> case p of
                        PFloat -> False
                        PDouble -> False
                        PInt -> covers (maxSigned bounds - minSigned bounds + 1)
                        PWord -> covers (maxUnsigned bounds + 1)
                        PChar -> covers (toInteger (fromEnum (maxBound :: Char)) + 1)
                        PByteArray -> False
                        PUnit -> False
            case rhss of
                rhs : _ | covered -> pure rhs
                _ -> failM "literal case has no default or proof of coverage"
    let branch = trExpr (BVar binder : env)
    ECaseLit e <$> trTy env result <*> pure keys <*> mapM branch rhss <*> branch def

{- | GHC can bind a value at another invisible specificity without inserting a cast.
Reconstruct nominal evidence for the two translated types when GHC considers them equal.
-}
trBinderRhs :: [Bnd] -> Id -> Core.CoreExpr -> M Expr
trBinderRhs env binder rhs = do
    when (markedSoloWorker binder && isNothing (soloWorkerParams binder rhs)) $
        failM "marked Solo# worker entry does not demand its marked parameter"
    translated <- trExprAt env (idType binder) rhs
    if markedUnitWorker binder
        then forceMarkedUnitEntry env binder translated
        else pure translated

-- | Elaborate the implicit nominal conversion at an argument or binding.
trExprAt :: [Bnd] -> R.Type -> Core.CoreExpr -> M Expr
trExprAt env expected rhs = do
    term <- trExpr env rhs
    let actual = exprType rhs
    if actual `eqType` expected
        then do
            bridge <- tryM $ do
                source <- trTy env actual
                target <- trTy env expected
                pure (if source == target then Nothing else bridgeCastTy source target)
            pure $ case bridge of
                Right (Just proof) -> ECast term proof
                _ -> term
        else
            if actual `eqTypeIgnoringMultiplicity` expected
                then coerceSubMult env actual expected term
                else pure term

-- | Translate a coercion between size predicates (@<#@, @<=#@, @SizeSub#@) to nominal kernel 'Co'.
trSizePredNomCo :: [Bnd] -> R.Coercion -> M Co
trSizePredNomCo env co = case co of
    R.Refl t -> CoRefl <$> trTy env t
    R.GRefl _ t R.MRefl -> CoRefl <$> trTy env t
    R.SubCo c -> trCo env c
    R.SymCo c -> CoSym <$> trSizePredNomCo env c
    R.TransCo c1 c2 -> CoTrans <$> trSizePredNomCo env c1 <*> trSizePredNomCo env c2
    R.TyConAppCo _ tc cos | Size.isSizePrimTyCon tc -> trCo env (R.TyConAppCo R.Nominal tc cos)
    _
        | coercionRole co == R.Nominal -> trCo env co
        | Just cNom <- setNominalRole_maybe (coercionRole co) co -> trCo env cNom
        | otherwise -> failM ("non-nominal coercion on size predicate: " ++ pp co)

-- | Unfold a local or external zero-bit size evidence helper and beta-reduce its arguments.
unfoldSizeEvidenceHelper :: Id -> [Core.CoreExpr] -> M (Maybe Core.CoreExpr)
unfoldSizeEvidenceHelper v args = do
    local <- M (\s -> Right (Map.lookup (idName v) (stLocalDefs s), s))
    tmpl <- case local of
        Just (_, rhs, False) -> pure (Just rhs)
        Just{} -> pure Nothing
        Nothing -> lookupExtUnfolding v
    pure $ do
        rhs <- tmpl
        let (binders, body) = Core.collectBinders rhs
        guard (length args <= length binders)
        let (usedBndrs, remBndrs) = splitAt (length args) binders
            scope = mkInScopeSet (exprsFreeVars (rhs : args))
            body' = Core.mkLams remBndrs body
        Just (CoreSubst.substExpr (CoreSubst.mkOpenSubst scope (zip usedBndrs args)) body')

-- | Translate a zero-bit size ordering evidence expression (@i <# j@ or @i <=# j@).
trSizeOrdEv :: [Bnd] -> Core.CoreExpr -> M SizeOrdEv
trSizeOrdEv env expr = case expr of
    Core.Tick _ e -> trSizeOrdEv env e
    Core.Cast e co -> do
        ev' <- trSizeOrdEv env e
        co' <- trSizePredNomCo env co
        pure (SOrdCast ev' (CoSizeOrdL co') (CoSizeOrdR co'))
    Core.Let (Core.NonRec b rhs) body
        | Var.isNonCoVarId b
        , not (isJoinId b)
        , Size.isSizeEvidencePredTy (idType b) ->
            let scope = mkInScopeSet (exprsFreeVars [rhs, body])
                body' = CoreSubst.substExpr (CoreSubst.mkOpenSubst scope [(b, rhs)]) body
             in trSizeOrdEv env body'
    _ -> case Core.collectArgs expr of
        (Core.Var v, [])
            | Just i <- indexOf v env -> pure (SOrdVar (nat i))
        (Core.Var v, _)
            | v == Size.sizeTokenId -> failM "outside the subset: lowered sizeToken#"
        (Core.Var v, [Core.Type k, Core.Type i])
            | v == Size.sizeReflLeId -> SOrdReflLe <$> trSizeSort k <*> trTy env i
        (Core.Var v, [Core.Type i])
            | v == Size.sizeZeroLeId -> SOrdZeroLe <$> trTy env i
            | v == Size.sizeUpLtId -> SOrdUpLt <$> trTy env i
            | v == Size.sizeFinInfId -> SOrdFinInf <$> trTy env i
            | v == Size.sizeLeInfId -> SOrdLeInf <$> trTy env i
            | v == Size.sizeExtZeroLeId -> SOrdExtZeroLe <$> trTy env i
        (Core.Var v, [Core.Type i, Core.Type j])
            | v == Size.sizeMaxLId -> SOrdMaxL <$> trTy env i <*> trTy env j
            | v == Size.sizeMaxRId -> SOrdMaxR <$> trTy env i <*> trTy env j
        (Core.Var v, [Core.Type k, Core.Type _, Core.Type _, Core.Type _, e1, e2])
            | v == Size.sizeTransLeId -> SOrdTransLe <$> trSizeSort k <*> trSizeOrdEv env e1 <*> trSizeOrdEv env e2
            | v == Size.sizeTransLtId -> SOrdTransLt <$> trSizeSort k <*> trSizeOrdEv env e1 <*> trSizeOrdEv env e2
            | v == Size.sizeTransLtLeId -> SOrdTransLtLe <$> trSizeSort k <*> trSizeOrdEv env e1 <*> trSizeOrdEv env e2
            | v == Size.sizeTransLeLtId -> SOrdTransLeLt <$> trSizeSort k <*> trSizeOrdEv env e1 <*> trSizeOrdEv env e2
            | v == Size.sizeMaxLubLtId -> SOrdMaxLubLt <$> trSizeSort k <*> trSizeOrdEv env e1 <*> trSizeOrdEv env e2
        (Core.Var v, [Core.Type _, Core.Type _, e1])
            | v == Size.sizeLtToLeId -> SOrdLtToLe <$> trSizeOrdEv env e1
            | v == Size.sizeUpMonoLeId -> SOrdUpMonoLe <$> trSizeOrdEv env e1
            | v == Size.sizeUpMonoLtId -> SOrdUpMonoLt <$> trSizeOrdEv env e1
            | v == Size.sizeLtUpId -> SOrdLtUp <$> trSizeOrdEv env e1
            | v == Size.sizeUpLeId -> SOrdUpLe <$> trSizeOrdEv env e1
            | v == Size.sizeFinMonoLeId -> SOrdFinMonoLe <$> trSizeOrdEv env e1
            | v == Size.sizeFinUnpackLeId -> SOrdFinUnpackLe <$> trSizeOrdEv env e1
            | v == Size.sizeFinLtId -> SOrdFinLt <$> trSizeOrdEv env e1
            | v == Size.sizeFinUnpackLtId -> SOrdFinUnpackLt <$> trSizeOrdEv env e1
            | v == Size.sizeExtLtToLeId -> SOrdExtLtToLe <$> trSizeOrdEv env e1
            | v == Size.sizeExtUpLeId -> SOrdExtUpLe <$> trSizeOrdEv env e1
            | v == Size.sizeExtLtToUpLeId -> SOrdExtLtToUpLe <$> trSizeOrdEv env e1
        (Core.Var v, [Core.Type _, Core.Type _, Core.Type _, e1, e2])
            | v == Size.sizeMaxLubLeId -> SOrdMaxLubLe <$> trSizeOrdEv env e1 <*> trSizeOrdEv env e2
            | v == Size.sizeExtMaxLubLeId -> SOrdExtMaxLubLe <$> trSizeOrdEv env e1 <*> trSizeOrdEv env e2
        (Core.Var v, args)
            | isNothing (indexOf v env) -> do
                mUnf <- unfoldSizeEvidenceHelper v args
                case mUnf of
                    Just e' -> withSeen (idName v) (trSizeOrdEv env e')
                    Nothing -> failM ("unsupported size ordering evidence: " ++ pp expr)
        _ -> failM ("unsupported size ordering evidence: " ++ pp expr)

-- | Peel the pointwise body @\\@m (ev :: m <# j) -> subEv@ of @sizeSubDelay#@, pushing casts inward.
peelSizeSubDelayLam :: Core.CoreExpr -> M (Var, Id, Core.CoreExpr)
peelSizeSubDelayLam expr = case expr of
    Core.Tick _ e -> peelSizeSubDelayLam e
    Core.Let (Core.NonRec b rhs) body
        | Var.isNonCoVarId b
        , not (isJoinId b)
        , Size.isSizeEvidencePredTy (idType b) ->
            let scope = mkInScopeSet (exprsFreeVars [rhs, body])
                body' = CoreSubst.substExpr (CoreSubst.mkOpenSubst scope [(b, rhs)]) body
             in peelSizeSubDelayLam body'
    Core.Cast inner co -> do
        (mVar, ltVar, body) <- peelSizeSubDelayLam inner
        let stripSub (R.SubCo c) = stripSub c
            stripSub c = c
        case stripSub co of
            R.Refl _ -> pure (mVar, ltVar, body)
            R.GRefl _ _ R.MRefl -> pure (mVar, ltVar, body)
            R.ForAllCo coTv _ _ _ _ (R.FunCo _ _ _ _ _ _ resCo) ->
                let resCo' = TySubst.substCo (TySubst.extendTvSubst TySubst.emptySubst coTv (R.TyVarTy mVar)) resCo
                 in pure (mVar, ltVar, Core.Cast body resCo')
            _ -> failM ("unsupported cast on sizeSubDelay# body: " ++ pp co)
    Core.Lam mVar (Core.Lam ltVar body)
        | isTyVar mVar && Var.isNonCoVarId ltVar && Size.isSizeOrdPredTy (idType ltVar) ->
            pure (mVar, ltVar, body)
    _ -> case Core.collectArgs expr of
        (Core.Var v, args) -> do
            mUnf <- unfoldSizeEvidenceHelper v args
            case mUnf of
                Just e' -> withSeen (idName v) (peelSizeSubDelayLam e')
                Nothing -> failM ("unsupported sizeSubDelay# pointwise body: " ++ pp expr)
        _ -> failM ("unsupported sizeSubDelay# pointwise body: " ++ pp expr)

{- | Translate a zero-bit size subtyping evidence expression (@SizeSub# a b@).
Fails closed on Phase-2 @sizeSubCov#@ and @sizeSubContra#@ (Merge #25b).
-}
trSizeSubEv :: [Bnd] -> Core.CoreExpr -> M SizeSubEv
trSizeSubEv env expr = case expr of
    Core.Tick _ e -> trSizeSubEv env e
    Core.Cast e co -> SubCast <$> trSizeSubEv env e <*> trSizePredNomCo env co
    Core.Let (Core.NonRec b rhs) body
        | Var.isNonCoVarId b
        , not (isJoinId b)
        , Size.isSizeEvidencePredTy (idType b) ->
            let scope = mkInScopeSet (exprsFreeVars [rhs, body])
                body' = CoreSubst.substExpr (CoreSubst.mkOpenSubst scope [(b, rhs)]) body
             in trSizeSubEv env body'
    _ -> case Core.collectArgs expr of
        (Core.Var v, _)
            | v == Size.sizeSubCovId -> failM "outside the subset: Phase-2 sizeSubCov# (tracked as Merge #25b)"
            | v == Size.sizeSubContraId -> failM "outside the subset: Phase-2 sizeSubContra# (tracked as Merge #25b)"
            | v == Size.sizeTokenId -> failM "outside the subset: lowered sizeToken#"
        (Core.Var v, [])
            | Just i <- indexOf v env -> pure (SSubVar (nat i))
        (Core.Var v, [Core.Type rep, Core.Type a])
            | v == Size.sizeSubReflId -> do
                unless (rep `eqType` liftedRepTy) $ failM ("non-lifted sizeSubRefl#: " ++ pp expr)
                SubRefl <$> trLiftedTy env a
        (Core.Var v, [Core.Type rep, Core.Type _, Core.Type _, Core.Type _, e1, e2])
            | v == Size.sizeSubTransId -> do
                unless (rep `eqType` liftedRepTy) $ failM ("non-lifted sizeSubTrans#: " ++ pp expr)
                SubTrans <$> trSizeSubEv env e1 <*> trSizeSubEv env e2
        (Core.Var v, [Core.Type r1, Core.Type r2, Core.Type mult, Core.Type _, Core.Type _, Core.Type _, Core.Type _, e1, e2])
            | v == Size.sizeSubFunId -> do
                unless (r1 `eqType` liftedRepTy && r2 `eqType` liftedRepTy) $ failM ("non-lifted sizeSubFun#: " ++ pp expr)
                SubFun ModeP unmatchableTy <$> trMultTy env mult <*> trSizeSubEv env e1 <*> trSizeSubEv env e2
        (Core.Var v, [Core.Type k, Core.Type i, Core.Type j, Core.Type fn1, Core.Type fn2, ordEv, pwFn])
            | v == Size.sizeSubDelayId -> do
                s <- trSizeSort k
                i' <- trTy env i
                j' <- trTy env j
                fn1' <- trTy env fn1
                fn2' <- trTy env fn2
                ordEv' <- trSizeOrdEv env ordEv
                (mVar, ltVar, body) <- peelSizeSubDelayLam pwFn
                pwEv <- trSizeSubEv (BVar ltVar : BVar mVar : env) body
                pure (SubDelay s i' j' fn1' fn2' ordEv' pwEv)
        (Core.Var v, args)
            | isNothing (indexOf v env) -> do
                mUnf <- unfoldSizeEvidenceHelper v args
                case mUnf of
                    Just e' -> withSeen (idName v) (trSizeSubEv env e')
                    Nothing -> failM ("unsupported size subtyping evidence: " ++ pp expr)
        _ -> failM ("unsupported size subtyping evidence: " ++ pp expr)

-- | Translate an expression.
trExpr :: [Bnd] -> Core.CoreExpr -> M Expr
trExpr env expr = case expr of
    Core.Var v
        | isUnitToken expr -> pure (ELit LUnit)
        | markedUnitWorker v -> failM "unsaturated marked unit worker"
        | Size.isCloseCoId v -> failM "outside the subset: Phase-2 closeCo# (tracked as Merge #25b)"
        | v == Size.sizeSubCovId -> failM "outside the subset: Phase-2 sizeSubCov# (tracked as Merge #25b)"
        | v == Size.sizeSubContraId -> failM "outside the subset: Phase-2 sizeSubContra# (tracked as Merge #25b)"
        | v == Size.sizeTokenId -> failM "outside the subset: lowered sizeToken#"
        | markedSoloWorker v -> failM "unsaturated marked Solo# worker"
        | Just _ <- indexOf v env -> varRef env v
        | Just dc <- isDataConWorkId_maybe v -> workerApp env dc [] []
        | Just dc <- isDataConWrapId_maybe v -> wrapperApp env dc [] []
        | Just cls <- isClassOpId_maybe v -> classOpApp env cls v [] []
        | otherwise -> varRef env v
    Core.App{} -> trApp env expr
    Core.Lam b body
        | isTyVar b -> do
            k <- trKind env (tyVarKind b)
            ETLam (trTermMode (Var.varTermMode b)) k <$> trExpr (BVar b : env) body
        | isCoVar b
        , Just (R.Representational, t1, t2) <- getEqPredTys_maybe (varType b) ->
            ECoLamR <$> trLiftedTy env t1 <*> trLiftedTy env t2 <*> trExpr (BVar b : env) body
        | isCoVar b -> case eqSides (varType b) of
            Just (t1, t2) -> do
                _ <- trKind env (typeKind t1)
                _ <- trKind env (typeKind t2)
                ECoLam <$> trTy env t1 <*> trTy env t2 <*> trExpr (BVar b : env) body
            Nothing -> failM ("non-nominal coercion lambda: " ++ pp b)
        | Size.isSizeOrdPredTy (idType b) ->
            ESizeOrdLam <$> trTy env (idType b) <*> trExpr (BVar b : env) body
        | Size.isSizeSubPredTy (idType b) -> case Size.splitSizeSubPred_maybe (idType b) of
            Just (rep, a, bTy)
                | rep `eqType` liftedRepTy ->
                    ESizeSubLam <$> trLiftedTy env a <*> trLiftedTy env bTy <*> trExpr (BVar b : env) body
            _ -> failM ("non-lifted SizeSub# lambda: " ++ pp b)
        | isNativeClassDictionaryId b && isRetained b body ->
            ELamR (trTermMode (Var.varTermMode b)) Dictionary <$> trMultTy env (Var.idMult b) <*> trTy env (idType b) <*> trExpr (BVar b : env) body
        | isRetained b body ->
            ELamR (trTermMode (Var.varTermMode b)) Required <$> trMultTy env (Var.idMult b) <*> trTy env (idType b) <*> trExpr (BVar b : env) body
        | otherwise -> ELam (trTermMode (Var.varTermMode b)) <$> trMultTy env (Var.idMult b) <*> trLiftedTy env (idType b) <*> trExpr (BVar b : env) body
    -- Zero-bit size ordering and subtyping let-bindings are compile-time evidence; inline them into their evidence consumers.
    Core.Let (Core.NonRec b rhs) body
        | Var.isNonCoVarId b
        , not (isJoinId b)
        , Size.isSizeEvidencePredTy (idType b) ->
            let scope = mkInScopeSet (exprsFreeVars [rhs, body])
                body' = CoreSubst.substExpr (CoreSubst.mkOpenSubst scope [(b, rhs)]) body
             in trExpr env body'
    -- GHC names a visible package before opening it. Inline the alias when
    -- its only occurrence is the scrutinee. Check the binder types too.
    Core.Let (Core.NonRec b pkg@(Core.Pack declared _ _)) (Core.Unpack w p (Core.Var scrut) body)
        | b == scrut
        , Var.isNonCoVarId b && not (isJoinId b)
        , idType b `eqType` declared
        , not (b `elemVarSet` exprFreeVars (Core.Lam w (Core.Lam p body))) ->
            trExpr env (Core.Unpack w p pkg body)
    -- Inline a single-use non-recursive binding that only feeds a non-retained case scrutinee.
    Core.Let (Core.NonRec b rhs) (Core.Case (Core.Var scrut) wild resTy alts)
        | b == scrut
        , Var.isNonCoVarId b && not (isJoinId b)
        , idType b `eqType` exprType rhs
        , not (any defaultWithBndrs alts)
        , not (any retainedAlt alts)
        , not (b `elemVarSet` tyCoVarsOfType resTy)
        , not (b `elemVarSet` tyCoVarsOfType (idType wild))
        , b == wild || not (any (\(Core.Alt _ bs altRhs) -> b `elemVarSet` exprFreeVars (Core.mkLams bs altRhs)) alts) ->
            trExpr env (Core.Case rhs wild resTy alts)
    -- See Note [Checking dead join points].
    Core.Let (Core.NonRec b rhs) body ->
        trNonRecLet env b rhs body (\local -> trExpr local body)
    Core.Let (Core.Rec [(b, rhs)]) body -> do
        a <- trLiftedTy env (idType b)
        rhs' <- trBinderRhs (BVar b : env) b rhs
        ELet TMultMany a (EFix a rhs') <$> trExpr (BVar b : env) body
    Core.Let (Core.Rec pairs) body -> trLetRec env (splitRecBinds pairs) body
    Core.Case scrut b resTy alts
        | Just field <- liftedSoloField (idType b) -> trSoloCase env field scrut b resTy alts
        | idType b `eqType` unboxedUnitTy
        , [Core.Alt tag [] arm] <- alts
        , isUnitAlternative tag -> do
            selected <- M $ \s -> Right (if stInType s then Nothing else literalUnitCase (stLocalDefs s) expr, s)
            maybe (trUnitCase env scrut b resTy arm) (trExprAt env resTy) selected
        | any defaultWithBndrs alts -> trCaseAlias env scrut b resTy alts
        | exprType scrut `eqType` matchabilityTy -> trCaseMatch env scrut b resTy alts
        | Just (tc, []) <- splitTyConApp_maybe (idType b)
        , Just p <- primitiveType tc ->
            trCaseLit env scrut b resTy alts p
        | let alts' = map stripDeadNonVanillaProof alts ->
            if any retainedAlt alts'
                then trCaseR env scrut b resTy alts'
                else
                    if null alts'
                        then do
                            eqs <- envEqs env
                            sig <- currentSig
                            case findApartCo eqs <|> findApartCallCo sig env eqs of
                                Just proof -> EAbsurd <$> trTy env resTy <*> pure proof
                                Nothing -> trCase env scrut b resTy []
                        else trCase env scrut b resTy alts'
    Core.Tick tickish e -> do
        checkTickish env tickish e
        trExpr env e
    Core.Cast e co -> do
        e' <- trExpr env e
        let Pair from to = coercionKind co
        -- Core Lint permits multiplicity changes introduced by simplification.
        unless (exprType e `eqTypeIgnoringMultiplicity` from) $
            failM ("cast operand differs from the coercion source: " ++ pp expr)
        case (kindRep_maybe (typeKind from), kindRep_maybe (typeKind to)) of
            (Just rep1, Just rep2) | rep1 `eqType` rep2 -> pure ()
            _ -> failM ("cast endpoints require the same runtime representation: " ++ pp co)
        br <- trCastBridge env (exprType e) from
        let e1 = maybe e' (ECast e') br
        if coHasSubMultProv co
            then do
                res <- tryM (coerceSubMult env (exprType e) from e1)
                case res of
                    Right e'' -> trDirectedCast env e'' co
                    Left err
                        | exprType e `eqTypeIgnoringMultiplicity` to -> do
                            _ <- trDirectedCast env e1 co
                            brTo <- trCastBridge env (exprType e) to
                            coerceSubMult env (exprType e) to (maybe e' (ECast e') brTo)
                        | otherwise -> failM err
            else do
                e'' <- coerceSubMult env (exprType e) from e1
                case coercionRole co of
                    R.Nominal -> ECast e'' <$> trCo env co
                    R.Representational -> ECastR e'' <$> trRCo env co
                    R.Phantom -> failM ("phantom cast on expression: " ++ pp co)
    Core.Lit l -> ELit <$> trLiteral l
    Core.Type t -> failM ("type in expression position: " ++ pp t)
    Core.Coercion co -> failM ("coercion in expression position: " ++ pp co)
    Core.Pack schema w payload -> EPack <$> trTy env schema <*> trTy env w <*> trExpr env payload
    Core.Unpack witness payload pkg body
        | let pkgTy = exprType pkg
        , R.ExistsTy _ binder schema <- coreFullView pkgTy
        , isTyVar witness && Var.isNonCoVarId payload && not (isJoinId payload)
        , varType witness `eqType` varType binder
        , idType payload `eqType` TySubst.substTyWith [binder] [R.TyVarTy witness] schema ->
            case pkg of
                Core.Pack declared w e ->
                    EUnpackPack <$> trMultTy env (Var.idMult payload) <*> trTy env declared <*> trTy env w <*> trExpr env e <*> trExpr (BVar payload : BVar witness : env) body
                _
                    | Core.Unpack w2 p2 (Core.Var owner) (Core.Case (Core.Var forced) cb result alts) <- body
                    , owner == payload
                    , forced == p2
                    , R.ExistsTy _ nativeInner schema2 <- coreFullView (idType payload)
                    , isTyVar w2 && Var.isNonCoVarId p2 && not (isJoinId p2)
                    , varType w2 `eqType` varType nativeInner
                    , idType p2 `eqType` TySubst.substTyWith [nativeInner] [R.TyVarTy w2] schema2
                    , all (\v -> not (v `elemVarSet` tyCoVarsOfType result)) [witness, payload, w2, p2] -> do
                        unless (idType cb `eqType` idType p2) (failM "nested package case binder differs from its payload type")
                        found <- tryM $ do
                            let inner = BVar p2 : BVar w2 : BVar payload : BVar witness : env
                                dropAt n es
                                    | freshFlagEs n es = pure (substEs n (termRepl (ETy TMatchability)) es)
                                    | otherwise = unsupportedOpening
                            let observed = case pkg of
                                    Core.Var root | isJust (bndOf root env) -> exactNestedRepack root witness payload w2 p2 cb alts
                                    _ -> alts
                            matched <- trCase inner (Core.Var p2) cb result observed
                            altsWithPayload <- case matched of
                                ELet _ _ (EVar Zero) (ECase _ (EVar Zero) _ xs) -> dropAt Zero xs
                                ECase _ (EVar Zero) _ xs -> pure xs
                                _ -> unsupportedOpening
                            altsWithOuter <- dropAt Zero altsWithPayload
                            arms <- dropAt (Succ Zero) altsWithOuter
                            outer <- trTy env pkgTy
                            package <- trExpr env pkg
                            r <- trTy env result
                            let two = Succ (Succ Zero)
                                demand =
                                    EUnpackNested
                                        (shiftTy Zero (shiftTy Zero outer))
                                        (EVar Zero)
                                        (shiftTy Zero (shiftTy Zero r))
                                        (shiftEs two (shiftEs two arms))
                            pure (ELet TMultMany outer package (ELet TMultMany (shiftTy Zero outer) (EVar Zero) demand))
                        case found of
                            Right closed -> pure closed
                            Left _ -> privateOpening witness payload pkg body
                _
                    | Core.Unpack w2 p2 inner@(Core.Var owner) call <- body
                    , owner == payload
                    , isTyVar w2 && Var.isNonCoVarId p2 && not (isJoinId p2)
                    , not (isLiftedTypeKind (varType w2))
                    , (Core.Var consumer, args) <- Core.collectArgs call
                    , Core.Var used : ts <- reverse args
                    , used == p2
                    , all Core.isTypeArg ts -> do
                        direct <- caseConsumer (BVar p2 : BVar w2 : BVar payload : BVar witness : env) consumer args p2
                        case direct of
                            Just caseBody -> trExpr env (Core.Unpack witness payload pkg (Core.Unpack w2 p2 inner caseBody))
                            Nothing -> privateOpening witness payload pkg body
                Core.Var owner
                    | Just (_, BPackage _) <- bndOf owner env
                    , Core.Case (Core.Var demanded) caseBinder result alternatives <- body
                    , demanded == payload
                    , let resultVars = tyCoVarsOfType result
                    , not (witness `elemVarSet` resultVars || payload `elemVarSet` resultVars) -> do
                        unless (idType caseBinder `eqType` idType payload) (failM "package case binder differs from its payload type")
                        matched <- trCase (BVar payload : BVar witness : env) (Core.Var payload) caseBinder result alternatives
                        case matched of
                            ELet _ _ (EVar Zero) (ECase _ (EVar Zero) _ arms)
                                | freshFlagEs Zero arms
                                , freshFlagEs (Succ Zero) arms ->
                                    let dropUnused = substEs Zero (termRepl (ETy TMatchability))
                                     in EUnpackCase <$> trTy env pkgTy <*> varRef env owner <*> trTy env result <*> pure (dropUnused (dropUnused arms))
                                | otherwise -> do
                                    schema <- trTy env pkgTy
                                    original <- varRef env owner
                                    resultTy <- trTy env result
                                    let body = substEs Zero (termRepl (EVar Zero)) arms
                                    pure (EObservedCase schema original original resultTy body)
                            ECase _ (EVar Zero) _ arms
                                | freshFlagEs Zero arms ->
                                    let dropUnused = substEs Zero (termRepl (ETy TMatchability))
                                     in EUnpackCase <$> trTy env pkgTy <*> varRef env owner <*> trTy env result <*> pure (dropUnused arms)
                                | otherwise -> do
                                    schema <- trTy env pkgTy
                                    original <- varRef env owner
                                    resultTy <- trTy env result
                                    pure (EObservedCase schema original original resultTy arms)
                            _ -> unsupportedOpening
                _
                    | not (isLiftedTypeKind (varType witness))
                    , (Core.Var consumer, args) <- Core.collectArgs body
                    , Core.Var used : ts <- reverse args
                    , used == payload
                    , all Core.isTypeArg ts -> do
                        direct <- caseConsumer (BVar payload : BVar witness : env) consumer args payload
                        case direct of
                            Just caseBody -> trExpr env (Core.Unpack witness payload pkg caseBody)
                            Nothing -> privateOpening witness payload pkg body
                _
                    | let fvs = exprFreeVars body
                    , not (witness `elemVarSet` fvs || payload `elemVarSet` fvs) ->
                        -- Keep the scrutinee so the kernel checks it before erasure.
                        ELet <$> trMultTy env (Var.idMult payload) <*> trTy env pkgTy <*> trExpr env pkg <*> (shiftE Zero <$> trExpr env body)
                _
                    | Just rhs <- lexicalBody witness payload pkgTy body -> do
                        strict <- tryM (ELet <$> trMultTy env (Var.idMult payload) <*> trTy env pkgTy <*> trExpr env pkg <*> trExpr (BPackage (setIdType payload pkgTy) : env) rhs)
                        case strict of
                            Right e -> pure e
                            Left _ -> privateOpening witness payload pkg body
                _ -> privateOpening witness payload pkg body
        | otherwise -> unsupportedOpening
  where
    privateOpening witness payload pkg body = do
        schema <- trTy env (exprType pkg)
        case schema of
            TExists _ k _ | isJust (typeRetKindDec k) -> EUnpack <$> trMultTy env (Var.idMult payload) <*> pure schema <*> trExpr env pkg <*> trTy env (exprType expr) <*> trExpr (BVar payload : BVar witness : env) body
            _ -> unsupportedOpening
    unsupportedOpening :: M a
    unsupportedOpening = failM ("existential unpack: " ++ pp expr)
    defaultWithBndrs (Core.Alt Core.DEFAULT bs _) = not (null bs)
    defaultWithBndrs _ = False
    -- See Note [Dead proof binders on non-vanilla alternatives].
    stripDeadNonVanillaProof alt@(Core.Alt (Core.DataAlt dc) bs rhs)
        | not (isVanillaDataCon dc && not (retainedTele dc))
        , (_, exs, eqSpec, theta, args, _) <- dataConFullSig dc
        , length bs == length exs + length eqSpec + length theta + length (dataConTeleBndrs dc) + length args + 1
        , co : rbs <- reverse bs
        , isCoVar co
        , isLocalId co
        , isJust (eqSides (varType co))
        , not (co `elemVarSet` exprFreeVars rhs) =
            Core.Alt (Core.DataAlt dc) (reverse rbs) rhs
    stripDeadNonVanillaProof alt = alt
    -- A retained match binds one coercion after the binders of the
    -- constructor (its existentials, equation coercions, theta, and fields).
    retainedAlt (Core.Alt (Core.DataAlt dc) bs _) =
        let (_, _, eqSpec, theta, args, _) = dataConFullSig dc
            nExs = length (dataConExTyCoVars dc)
            nEqs = case dataConGadtProof_maybe dc of
                Just (_, fs) -> length fs
                Nothing -> case dataConRetainedResultProofs dc of
                    [] -> length eqSpec
                    rps -> length rps
         in case reverse bs of
                co : _ -> isCoVar co && length bs == nExs + nEqs + length theta + length (dataConTeleBndrs dc) + length args + 1
                [] -> False
    retainedAlt _ = False

{- Note [Demand and repack under a lexical existential]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A repack at the original schema, witness, and payload has the type and
runtime representation of the unopened package. Bind the package in a
lazy let. Replace each exact repack with that let variable.

A direct ordinary case on the payload keeps its witness binder in the
arms. A nested opening that discards both payloads keeps both lazy lets.
The native payload Id identifies each use. The rewrite checks
each enclosing lambda type for occurrences of either private binder.

The general opening retains the package expression at each use of the
private field. Its witness can have kind KType or KFun. KApp checks
TypeRetKind on its result, so applying a private function cannot yield
a reifiable KTy index. At a cast package the private field uses the
witness of the target schema. See PackedWitness in DHCore.Dep.Step.
-}

{- Note [Direct payload case through a consumer]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A vector consumer can receive an erased natural index and a vector at
that index. At a fully applied call, inspect one real unfolding. Its head
must case on the supplied payload. Keep every type argument and let the
ordinary direct-case translator check the result, binders and alternatives.
For a let-bound lambda, its free variables must still name their original
binders at the call. A nested consumer may use both observed witnesses.
-}

-- | Expose a direct case at the head of a fully applied unary consumer.
caseConsumer :: [Bnd] -> Id -> [Core.CoreExpr] -> Id -> M (Maybe Core.CoreExpr)
caseConsumer env consumer args payload = do
    local <- M (\s -> Right (Map.lookup (idName consumer) (stLocalDefs s), s))
    tmpl <- case bndOf consumer env of
        Just (depth, BCaseDef _ rhs)
            | let intervening = take (depth + 1) env
            , all (\v -> isNothing (indexOf v intervening)) (nonDetEltsUniqSet (exprFreeVars rhs)) ->
                pure (Just rhs)
            | otherwise -> pure Nothing
        _ -> case local of
            Just (_, rhs, _) -> pure (Just rhs)
            Nothing
                | isNothing (bndOf consumer env) -> lookupExtUnfolding consumer
                | otherwise -> pure Nothing
    pure $ do
        rhs <- tmpl
        (binders, body) <- caseLambda rhs
        guard (length binders == length args && exprType rhs `eqType` idType consumer)
        guard (and (zipWith argumentFits args (applyTypeToArgHoles TySubst.emptySubst (idType consumer) args)))
        let scope = mkInScopeSet (exprsFreeVars (rhs : args))
            applied = CoreSubst.substExpr (CoreSubst.mkOpenSubst scope (zip binders args)) body
        case applied of
            c@(Core.Case (Core.Var actual) _ _ _) | actual == payload -> Just c
            _ -> Nothing

-- | A consumer first inspects its final term argument. Earlier binders are erased.
caseLambda :: Core.CoreExpr -> Maybe ([Var], Core.CoreExpr)
caseLambda rhs = case Core.collectBinders rhs of
    (binders, body@(Core.Case (Core.Var tested) _ _ _))
        | field : tvs <- reverse binders
        , Var.isNonCoVarId field && field == tested && all isTyVar tvs ->
            Just (binders, body)
    _ -> Nothing

{- Note [Repacking both observed witnesses]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The nested ordinary case opens a named package twice. Its two lazy
bindings both erase to the original package. An exact nested repack also
erases to that package when the case arm refers to the original field.
The ordinary case binder names the same scrutinee in 'trCase'. Check the
two schemas, both witness Ids and the final field Id before this rewrite.
An arm can still build a new package with a different field or witness.
-}

-- | Recognize the original package in an ordinary nested case alternative.
exactNestedRepack :: Id -> Var -> Id -> Var -> Id -> Id -> [Core.CoreAlt] -> [Core.CoreAlt]
exactNestedRepack root outer innerPackage inner field caseBinder = map arm
  where
    private = [root, outer, innerPackage, inner, field, caseBinder]
    arm a@(Core.Alt dc bs rhs)
        | any (`elem` private) bs = a
        | otherwise = Core.Alt dc bs (go rhs)
    go (Core.Pack outerTy (R.TyVarTy a) (Core.Pack innerTy (R.TyVarTy b) (Core.Var x)))
        | a == outer
        , b == inner
        , x == field || x == caseBinder
        , outerTy `eqType` idType root
        , innerTy `eqType` idType innerPackage =
            Core.Var root
    go (Core.App f x) = Core.App (go f) (go x)
    go (Core.Lam b e) | b `notElem` private = Core.Lam b (go e)
    go (Core.Case e b ty as) | b `notElem` private = Core.Case (go e) b ty (map arm as)
    go e = e

-- | Replace exact repacks and direct payload demands under applications and lambdas.
lexicalBody :: Var -> Id -> R.Type -> Core.CoreExpr -> Maybe Core.CoreExpr
lexicalBody witness payload pkgTy = go
  where
    independent e =
        let fvs = exprFreeVars e
         in not (witness `elemVarSet` fvs || payload `elemVarSet` fvs)
    go e | independent e = Just e
    go (Core.Pack schema (R.TyVarTy w) (Core.Var p))
        | w == witness, p == payload, schema `eqType` pkgTy = Just (Core.Var (setIdType payload pkgTy))
    go (Core.Unpack w2 p2 (Core.Var owner) rhs)
        | owner == payload
        , R.ExistsTy _ binder schema <- coreFullView (idType owner)
        , isTyVar w2 && Var.isNonCoVarId p2 && not (isJoinId p2)
        , varType w2 `eqType` varType binder
        , idType p2 `eqType` TySubst.substTyWith [binder] [R.TyVarTy w2] schema
        , let fvs = exprFreeVars rhs
        , all (\v -> not (v `elemVarSet` fvs)) [witness, payload, w2, p2] =
            Just (Core.Let (Core.NonRec (setIdType p2 pkgTy) (Core.Var (setIdType payload pkgTy))) rhs)
    go e@(Core.Case (Core.Var p) _ _ _)
        | p == payload = Just (Core.Unpack witness payload (Core.Var (setIdType payload pkgTy)) e)
    go (Core.App f x) = Core.App <$> go f <*> go x
    go (Core.Lam b e)
        | b /= witness, b /= payload, independent (Core.Type (varType b)) = Core.Lam b <$> go e
    go _ = Nothing

{- Note [Checking Core ticks]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The kernel has no tick expression form, so the importer drops each 'Core.Tick'.
Before it drops the tick, 'checkTickish' checks the same invariants as
@GHC.Core.Lint.lintCoreExpr (Tick ...)@:

1. Each variable in 'Breakpoint' free-variable metadata must be a live,
   non-coercion term 'Id' (not a @type data@ constructor) that is in scope
   with a matching binder type and valid zero-arity join status.
2. When the tick does not have soft scope ('tickishHasSoftScope'), the
   enclosed expression must not jump to an enclosing join point
   (@markAllJoinsUnderTick@).
-}

-- | Validate Core tick metadata before dropping the tick (see Note [Checking Core ticks]).
checkTickish :: [Bnd] -> CoreTickish -> Core.CoreExpr -> M ()
checkTickish env tickish body = do
    case tickish of
        Breakpoint _ _ ids -> forM_ ids (checkBreakpointId env)
        _ -> pure ()
    unless (tickishHasSoftScope tickish) $
        forM_ (nonDetEltsUniqSet (exprFreeVars body)) $ \v ->
            when (isJoinId v) $
                failM ("join jump under scoped tick: " ++ pp v)

-- | Check one free variable listed in a 'Breakpoint' tick (see Note [Checking Core ticks]).
checkBreakpointId :: [Bnd] -> Id -> M ()
checkBreakpointId env v = do
    unless (Var.isNonCoVarId v) $
        failM ("breakpoint free variable is not a term Id: " ++ pp v)
    when (isDeadOcc (idOccInfo v)) $
        failM ("dead Id in breakpoint tick: " ++ pp v)
    when (maybe False (isTypeDataTyCon . dataConTyCon) (isDataConId_maybe v)) $
        failM ("type data constructor in breakpoint tick: " ++ pp v)
    case bndOf v env of
        Just (_, bnd) -> case bnd of
            BPackage _ ->
                when (isJoinId v) $
                    failM ("join Id in breakpoint tick: " ++ pp v)
            _ -> case bndVar v bnd of
                Just w -> do
                    when (isGlobalId v && isLocalId w && not (isWiredIn v)) $
                        failM ("global breakpoint Id shadowed by local binder: " ++ pp v)
                    when (isJoinId v || isJoinId w)
                        $ unless (isJoinId v && isJoinId w && idJoinArity v == idJoinArity w && idJoinArity v == 0)
                        $ failM ("invalid join Id in breakpoint tick: " ++ pp v)
                    unless (idType v `eqType` idType w) $
                        failM ("breakpoint Id type differs from binder: " ++ pp v)
                Nothing -> failM ("out-of-scope breakpoint Id: " ++ pp v)
        Nothing -> do
            when (isJoinId v) $
                failM ("invalid join Id in breakpoint tick: " ++ pp v)
            unless (isGlobalId v) $
                failM ("out-of-scope breakpoint Id: " ++ pp v)
  where
    bndVar _ (BVar w) = Just w
    bndVar _ (BPrimVar w) = Just w
    bndVar _ (BCaseDef w _) = Just w
    bndVar _ (BUnitJoin w) = Just w
    bndVar _ (BDef w _ _) = Just w
    bndVar _ (BUpDef w _ _) = Just w
    bndVar _ (BDefGroup w _ _ _ _ _) = Just w
    bndVar target (BGroup _ members) = fst <$> find ((== target) . fst) members
    bndVar _ _ = Nothing

-- | Substitute the selected literal for the whole-case binder in each arm.
trCaseMatch :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> M Expr
trCaseMatch env scrut binder result alts = do
    unless (idType binder `eqType` matchabilityTy) $ failM "case binder of the wrong Matchability type"
    arms <- mapM arm alts
    let keys = map fst arms
    unless (keys == nub keys) $ failM "duplicate Matchability alternative"
    let branch flag = case lookup (Just flag) arms <|> lookup Nothing arms of
            Just rhs -> substE Zero (termRepl (EMatch flag)) <$> trExpr (BVar binder : env) rhs
            Nothing -> failM ("no Matchability alternative for " ++ show flag)
    ECaseMatch <$> trExpr env scrut <*> trTy env result <*> branch Matchable <*> branch Unmatchable
  where
    arm (Core.Alt Core.DEFAULT [] rhs) = pure (Nothing, rhs)
    arm (Core.Alt (Core.DataAlt dc) [] rhs) | Just f <- matchLiteral dc = pure (Just f, rhs)
    arm _ = failM "invalid Matchability constructor or alternative binders"

{- Note [Unboxed unit join arguments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC can give a local join one unused argument of type (# #). A jump with
the wired unboxed unit already supplies a value. Bind the lifted result
lazily and use that binder at the jump. This preserves demand on the join
body and the scope of its free variables. A general unboxed expression at
the call site can diverge, so require the actual unit worker at each use.
A dominating case identifies its scrutinee and case binder with the
selected constructor. A repeated case can select that arm using the
original field binders. The dominating case still evaluates the scrutinee.

A jump in the body of a nested join remains in tail position when every
use of that join is also a saturated tail jump. If the shared result
cannot be checked before its caller supplies a refinement, replace these
jumps with the original right-hand side by capture-avoiding substitution.
An empty case can then use the nominal equalities in its own branch.
-}

-- | Check the join signature and the absence of the token in terms and types.
unitJoin :: Id -> Core.CoreExpr -> Id -> Core.CoreExpr -> Bool
unitJoin join fun token rhs =
    isJoinId join
        && idJoinArity join == 1
        && Var.isNonCoVarId token
        && idType token `eqType` unboxedUnitTy
        && idType join `eqType` exprType fun
        && isLiftedTypeKind (typeKind (exprType rhs))
        && not (token `elemVarSet` exprFreeVars rhs || join `elemVarSet` exprFreeVars rhs)

-- | Recognize the wired value, including its type on a raw Core input.
isUnitToken :: Core.CoreExpr -> Bool
isUnitToken (Core.Var v) = v == dataConWorkId unboxedUnitDataCon && idType v `eqType` unboxedUnitTy
isUnitToken _ = False

{- | Replace validated jumps with a variable of the result type. A jump can
occur in the tail of a case, let, or nested join. Check all occurrences
before selecting an arm. See Note [Unboxed unit join arguments].
-}
stripUnitJumps :: Id -> R.Type -> Core.CoreExpr -> Maybe Core.CoreExpr
stripUnitJumps join result = go
  where
    mentions e = join `elemVarSet` exprFreeVars e
    go e | not (mentions e) = Just e
    go (Core.App (Core.Var f) arg) | f == join, idType f `eqType` idType join, isUnitToken arg = Just (Core.Var (setIdType (zapJoinId join) result))
    go (Core.Case scrut binder ty alts)
        | not (mentions scrut || mentions (Core.Type ty) || annotation binder) =
            Core.Case scrut binder ty <$> mapM arm alts
    go (Core.Let (Core.NonRec inner fun@(Core.Lam token rhs)) body)
        | unitJoin inner fun token rhs
        , not (annotation inner || annotation token)
        , isJust (stripUnitJumps inner (exprType rhs) body) =
            Core.Let <$> (Core.NonRec inner . Core.Lam token <$> go rhs) <*> go body
    go (Core.Let bind e)
        | not (any mentions (Core.rhssOfBind bind)) && not (any annotation (Core.bindersOf bind)) = Core.Let bind <$> go e
    go _ = Nothing
    arm (Core.Alt tag bs rhs) | not (any annotation bs) = Core.Alt tag bs <$> go rhs
    arm _ = Nothing
    annotation v = mentions (Core.Type (varType v)) || Var.isNonCoVarId v && mentions (Core.Type (Var.idMult v))

-- | Specialize repeated cases on the paths to a one-token join.
specialiseUnitJoin :: Id -> Core.CoreExpr -> Core.CoreExpr -> Maybe Core.CoreExpr
specialiseUnitJoin join rhs body
    | not (mentions body) = Nothing
    | otherwise = do
        result <- visit [] body
        if mentions result then Nothing else Just result
  where
    free = exprFreeVars rhs
    mentions e = join `elemVarSet` exprFreeVars e
    visit _ e | not (mentions e) = Just e
    visit facts (Core.Case (Core.Var tested) old _ arms)
        | Just known <- lookup tested facts = select old arms known >>= visit facts
    visit facts (Core.Case scrut binder ty alts)
        | safeBinder facts binder = Core.Case scrut binder ty <$> mapM (arm facts scrut binder) alts
    visit facts (Core.App (Core.Var f) arg)
        | f == join && isUnitToken arg
        , Core.Case (Core.Var tested) old _ arms <- rhs =
            lookup tested facts >>= select old arms
    visit _ _ = Nothing

    arm facts scrut binder (Core.Alt tag bs e)
        | all (safeBinder facts) bs =
            let next = case (scrut, tag) of
                    (Core.Var v, Core.DataAlt dc)
                        | isVanillaDataCon dc
                        , Just (tc, _) <- splitTyConApp_maybe (idType v)
                        , tc == dataConTyCon dc ->
                            let known = (dc, binder, bs)
                             in (v, known) : (binder, known) : facts
                    _ -> facts
             in Core.Alt tag bs <$> visit next e
        | otherwise = Nothing
    safeBinder facts v =
        v /= join && not (v `elemVarSet` free) && all (\(key, (_, binder, fields)) -> v /= key && v /= binder && v `notElem` fields) facts

    select old arms (dc, binder, fields) = do
        Core.Alt tag bs e <- find (matches (Core.DataAlt dc)) arms <|> find (matches Core.DEFAULT) arms
        let actual = if tag == Core.DEFAULT then [] else fields
            pairs = zip (old : bs) (binder : actual)
        if length bs /= length actual || not (all compatible pairs)
            then Nothing
            else
                let env = [(from, Core.Var to) | (from, to) <- pairs]
                    scope = mkInScopeSet (exprsFreeVars (e : map snd env))
                 in Just (CoreSubst.substExpr (CoreSubst.mkOpenSubst scope env) e)
    matches tag (Core.Alt other _ _) = tag == other
    compatible (a, b) = Var.isNonCoVarId a && Var.isNonCoVarId b && idType a `eqType` idType b && isLiftedTypeKind (typeKind (idType a))

{- Note [Checking dead join points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Core Lint checks the right-hand side of every join-point binding,
even when the body never jumps to it. The importer therefore never drops
a dead join point: 'trNonRecLet' translates its binder type and right-hand
side and binds it in an 'ELet' so the kernel checks it as well. For a dead
one-token unboxed-unit join ('unitJoin'), 'trNonRecLet' emits the 'ELet'
directly without specialization or substitution fallback so the right-hand
side cannot be skipped.
-}

-- | Bind a nonrecursive local definition, including a one-token join.
trNonRecLet :: [Bnd] -> Id -> Core.CoreExpr -> Core.CoreExpr -> ([Bnd] -> M Expr) -> M Expr
trNonRecLet env join fun@(Core.Lam token rhs) body rest
    | unitJoin join fun token rhs =
        if not (join `elemVarSet` exprFreeVars body)
            then ELet TMultMany <$> trLiftedTy env (exprType rhs) <*> trExpr env rhs <*> rest (BUnitJoin join : env)
            else do
                jumps <- maybe (failM "unsaturated or non-tail unboxed-unit join: expected its literal unit argument") pure (stripUnitJumps join (exprType rhs) body)
                case specialiseUnitJoin join rhs body of
                    Just chosen -> trExpr env chosen
                    Nothing -> do
                        shared <- tryM (ELet TMultMany <$> trLiftedTy env (exprType rhs) <*> trExpr env rhs <*> rest (BUnitJoin join : env))
                        case shared of
                            Right e -> pure e
                            Left _ -> do
                                let scope = mkInScopeSet (exprsFreeVars [rhs, jumps])
                                trExpr env (CoreSubst.substExpr (CoreSubst.mkOpenSubst scope [(setIdType (zapJoinId join) (exprType rhs), rhs)]) jumps)
trNonRecLet env b rhs source rest = do
    let binder
            | not (isJoinId b), Just _ <- caseLambda rhs = BCaseDef b rhs
            | otherwise = BVar b
    mp <- trMultTy env (Var.idMult b)
    ty <- trLiftedTy env (idType b)
    value <- trBinderRhs env b rhs
    body <- rest (binder : env)
    pure $ case rhs of
        Core.Var _ | b `elemVarSet` exprFreeVars source, freshFlagEs Zero [body] -> substE Zero (termRepl value) body
        _ -> ELet mp ty value body

-- | Translate an application spine.
trApp :: [Bnd] -> Core.CoreExpr -> M Expr
trApp env expr = case Core.collectArgs expr of
    (Core.Var v, args)
        | markedSoloWorker v -> trMarkedSoloCall env v args
        | markedUnitWorker v -> trMarkedUnitCall env v args
        | returnsUnit (idType v)
        , any (\arg -> not (Core.isTyCoArg arg) && not (isLiftedTypeKind (typeKind (exprType arg)))) args ->
            failM "native unit worker calls require lifted arguments"
    (Core.Var v, args)
        | v == primOpId IntAddOp -> case args of
            [a, b]
                | exprType expr `eqType` intPrimTy
                , exprType a `eqType` intPrimTy
                , exprType b `eqType` intPrimTy -> do
                    width <- M (\st -> Right (nativeIntWidth (stLiteralBounds st), st))
                    case width of
                        Nothing -> failM "IntAddOp needs a known native target width"
                        Just w -> EIntAdd w <$> trExpr env a <*> trExpr env b
            _ -> failM "IntAddOp must have two Int# value operands and an Int# result"
    (Core.Var v, _)
        | Size.isCloseCoId v -> failM "outside the subset: Phase-2 closeCo# (tracked as Merge #25b)"
        | v == Size.sizeSubCovId -> failM "outside the subset: Phase-2 sizeSubCov# (tracked as Merge #25b)"
        | v == Size.sizeSubContraId -> failM "outside the subset: Phase-2 sizeSubContra# (tracked as Merge #25b)"
        | v == Size.sizeTokenId -> failM "outside the subset: lowered sizeToken#"
    (Core.Var v, Core.Type k : Core.Type i : Core.Type fn : g : rest)
        | v == Size.delayPrimId || v == Size.delayId -> do
            s <- trSizeSort k
            i' <- trTy env i
            fn' <- trTy env fn
            g' <- trExpr env g
            let base = EDelay s i' fn' g'
            if null rest
                then pure base
                else applyCoreArgs env (exprType (Core.mkApps (Core.Var v) [Core.Type k, Core.Type i, Core.Type fn, g])) base rest
    (Core.Var v, Core.Type k : Core.Type i : Core.Type j : Core.Type fn : ordEv : d : rest)
        | v == Size.forcePrimId || v == Size.forceId -> do
            j' <- trTy env j
            ev' <- trSizeOrdEv env ordEv
            d' <- trExpr env d
            let base = EForce j' ev' d'
            if null rest
                then pure base
                else applyCoreArgs env (exprType (Core.mkApps (Core.Var v) [Core.Type k, Core.Type i, Core.Type j, Core.Type fn, ordEv, d])) base rest
    (Core.Var v, Core.Type rep : Core.Type a : Core.Type b : subEv : e : rest)
        | v == Size.coerceSizePrimId || v == Size.coerceSizeId -> do
            unless (rep `eqType` liftedRepTy) $ failM ("non-lifted coerceSize#: " ++ pp expr)
            ev' <- trSizeSubEv env subEv
            e' <- trExpr env e
            let base = ECoerceSize e' ev'
            if null rest
                then pure base
                else applyCoreArgs env (exprType (Core.mkApps (Core.Var v) [Core.Type rep, Core.Type a, Core.Type b, subEv, e])) base rest
    (Core.Var v, args)
        | Just (i, BUnitJoin _) <- bndOf v env -> case args of
            [arg] | isUnitToken arg -> pure (EVar (nat i))
            _ -> failM "unboxed-unit join requires its literal unit argument"
        | Nothing <- indexOf v env
        , Just dc <- isDataConWorkId_maybe v -> do
            let (univ, _, _, _, _, _) = dataConFullSig dc
                leadTvs = univ ++ takeWhile isTyVar (dataConExTyCoVars dc)
                (tyArgs, rest) = splitAt (length leadTvs) args
            ts <- mapM typeArg tyArgs
            workerApp env dc ts rest
        | Nothing <- indexOf v env
        , Just dc <- isDataConWrapId_maybe v -> do
            let (tyArgs, rest) = splitAt (length (dataConUserTyVars dc)) args
            ts <- mapM typeArg tyArgs
            wrapperApp env dc ts rest
        | Just cls <- isClassOpId_maybe v
        , isNothing (indexOf v env) || isKindMaskedClassOp cls v args -> do
            let (selTvs, _) = splitForAllVars (idType v)
                (tyArgs, rest) = splitAt (length selTvs) args
            ts <- mapM typeArg tyArgs
            classOpApp env cls v ts rest
    (Core.Var v, args@(Core.Type k : _))
        | Just m <- nameModule_maybe (idName v)
        , moduleNameString (moduleName m) == "GHC.Exists"
        , getOccString v `elem` ["withExists", "mapExists", "uncurryExists"]
        , isTypeRetGhcKind k || any (not . Core.isTypeArg) args
        , all (\tv -> isJust (bndOf tv env)) [v' | Core.Type t <- args, v' <- nonDetEltsUniqSet (tyCoVarsOfType t)] -> do
            rhs <- lookupExtUnfolding v
            case rhs of
                Just tmpl
                    | Core.Unpack{} <- snd (Core.collectBinders tmpl)
                    , exprType tmpl `eqType` idType v
                    , and (zipWith argumentFits args (applyTypeToArgHoles TySubst.emptySubst (idType v) args)) ->
                        withSeen (idName v) $ do
                            actuals <- mapM exposeCallback args
                            let (binders, body) = Core.collectBinders tmpl
                                supplied = zip binders actuals
                                scope = mkInScopeSet (exprsFreeVars (tmpl : actuals))
                                rest = Core.mkLams (drop (length supplied) binders) body
                                specialized = CoreSubst.substExpr (CoreSubst.mkOpenSubst scope supplied) rest
                            trExpr env (simplifyCallback (simpleOptExpr defaultSimpleOpts (Core.mkApps specialized (drop (length supplied) actuals))))
                _ -> varRef env v >>= \f -> applyCoreArgs env (idType v) f args
    (Core.Var v, args@(Core.Type k : _))
        | isTypeRetGhcKind k && bindsExistentialKind (idType v) -> do
            definitions <- M (\s -> Right (stLocalDefs s, s))
            let ordinary = varRef env v >>= \f -> applyCoreArgs env (idType v) f args
            case Map.lookup (idName v) definitions of
                Just (owner, rhs, False)
                    | owner == v
                    , exprType rhs `eqType` idType v
                    , and (zipWith argumentFits args (applyTypeToArgHoles TySubst.emptySubst (idType v) args)) -> do
                        let applied = localUnitResult definitions (simpleOptExpr defaultSimpleOpts (Core.mkApps rhs args))
                        if exprType applied `eqType` exprType expr
                            then do
                                specialized <- tryM (withSeen (idName v) (trExpr env applied))
                                either (const ordinary) pure specialized
                            else ordinary
                _ -> ordinary
    (f, args) -> do
        f' <- trExpr env f
        applyCoreArgs env (exprType f) f' args
  where
    typeArg (Core.Type t) = pure t
    typeArg _ = failM "expected a type argument"

-- | The first type parameter supplies the kind of a package argument or result.
bindsExistentialKind :: R.Type -> Bool
bindsExistentialKind ty = case coreFullView ty of
    R.ForAllTy _ (Bndr k _) body
        | isTyVar k && isLiftedTypeKind (varType k) -> telescope k body
    _ -> False
  where
    telescope k t = case coreFullView t of
        R.ForAllTy _ _ body -> telescope k body
        R.FunTy _ _ _ dom cod -> package k dom || telescope k cod
        _ -> package k t
    package k t = case coreFullView t of
        R.ExistsTy _ b _ -> varType b `eqType` R.TyVarTy k
        _ -> False

{- Note [Native lifted singleton results]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Keep the wired Solo# result and the original binding. A consuming case
forces the producer and binds its lifted field lazily. The whole case
binder must be dead. The worker's lifted function type is an ordinary
value type, so the existing environment records one checked SlotVal.

A marked CBV call is accepted only at full saturation with matching
arguments. Its exact local definition must begin by demanding the marked
parameter. The same check applies to recursive calls. This preserves the
entry demand without adding a CBV interface contract to arbitrary imports.
-}

-- | Recognize the wired unboxed singleton with one lifted field.
liftedSoloField :: R.Type -> Maybe R.Type
liftedSoloField t = do
    (tc, [rep, field]) <- splitTyConApp_maybe t
    guard (tc == tupleTyCon Unboxed 1 && rep `eqType` liftedRepTy && isLiftedTypeKind (typeKind field))
    pure field

-- | The runtime kind of the wired singleton with a lifted component.
liftedSoloKind :: R.Type
liftedSoloKind = typeKind (mkTyConApp (tupleTyCon Unboxed 1) [liftedRepTy, intTy])

-- | Translate the exact one-field alternative and leave the producer in scope.
trSoloCase :: [Bnd] -> R.Type -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> M Expr
trSoloCase env payload scrut binder result [Core.Alt (Core.DataAlt dc) [field] arm]
    | dc == tupleDataCon Unboxed 1
    , localValue binder && localValue field && binder /= field
    , all ((== ModeP) . trTermMode . Var.varTermMode) [binder, field]
    , let mult = Var.idMult field
    , isOneTy mult || isManyTy mult
    , Var.idMult binder `eqType` mult
    , exprType scrut `eqType` idType binder
    , idType field `eqType` payload
    , exprType arm `eqType` result
    , isLiftedTypeKind (typeKind result) || result `eqType` unboxedUnitTy
    , not (binder `elemVarSet` exprsFreeVars [Core.Type result, Core.Type (idType field), arm]) = do
        a <- trLiftedTy env payload
        producer <- trExpr env scrut
        alternative <- trExprAt (BVar field : env) result arm
        let branch = ELam ModeP (if isOneTy mult then TMultOne else TMultMany) a
        if result `eqType` unboxedUnitTy
            then pure (unitSoloCase producer (branch (delaySoloResult alternative)))
            else pure (ECaseSolo producer (branch alternative))
  where
    localValue v = isLocalId v && Var.isNonCoVarId v && not (isJoinId v)
trSoloCase _ _ _ _ _ _ =
    failM "Solo# case requires one wired alternative with matching programmatic One or Many binders, a lifted field, a lifted or wired unit result, and a dead whole binder"

-- | Identify marked workers whose result uses the native singleton rule.
markedSoloWorker :: Id -> Bool
markedSoloWorker v = any isMarkedCbv (fromMaybe [] (idCbvMarks_maybe v)) && returnsSolo (idType v)
  where
    returnsSolo t = case coreFullView t of
        R.FunTy _ _ _ _ r -> returnsSolo r
        R.ForAllTy _ _ r -> returnsSolo r
        R.DepFunTy _ _ r -> returnsSolo r
        r -> isJust (liftedSoloField r)

-- | Check the local definition whose entry demand accounts for its CBV marks.
soloWorkerParams :: Id -> Core.CoreExpr -> Maybe [Var]
soloWorkerParams v rhs = do
    let marks = fromMaybe [] (idCbvMarks_maybe v)
        (params, body) = Core.collectBinders rhs
    guard (Var.isNonCoVarId v && not (isJoinId v) && exprType rhs `eqType` idType v)
    guard (all (\p -> isLocalId p && Var.isNonCoVarId p && not (isJoinId p)) params)
    guard (length marks <= length params)
    case [p | (mark, p) <- zip marks params, isMarkedCbv mark] of
        [p] | Core.Case (Core.Var forced) _ _ (_ : _) <- body
            , forced == p && idType forced `eqType` idType p -> pure params
        _ -> Nothing

-- | Keep a marked call only when the exact local worker supplies its demand.
trMarkedSoloCall :: [Bnd] -> Id -> [Core.CoreExpr] -> M Expr
trMarkedSoloCall env worker args = do
    definitions <- M (\s -> Right (stLocalDefs s, s))
    case Map.lookup (idName worker) definitions of
        Just (owner, rhs, _)
            | worker == owner && idType worker `eqType` idType owner
            , idCbvMarks_maybe worker == idCbvMarks_maybe owner
            , Just params <- soloWorkerParams owner rhs
            , length params == length args
            , and (zipWith (\p a -> not (Core.isTyCoArg a) && exprType a `eqType` idType p) params args) -> do
                f <- varRef env worker
                applyCoreArgs env (idType worker) f args
        _ -> failM "marked Solo# worker requires a saturated local call with checked entry demand"

-- | The wired nullary unit case and its default-only form.
isUnitAlternative :: Core.AltCon -> Bool
isUnitAlternative (Core.DataAlt dc) = dc == unboxedUnitDataCon
isUnitAlternative Core.DEFAULT = True
isUnitAlternative _ = False

-- | Force exact wired unit with a dead whole-case binder.
trUnitCase :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> Core.CoreExpr -> M Expr
trUnitCase env scrut binder result arm
    | isLocalId binder && Var.isNonCoVarId binder && not (isJoinId binder)
    , trTermMode (Var.varTermMode binder) == ModeP
    , exprType scrut `eqType` unboxedUnitTy
    , exprType arm `eqType` result
    , not (binder `elemVarSet` exprsFreeVars [Core.Type result, arm]) =
        consumeUnitResult <$> trExpr env scrut <*> trTy env result <*> trExprAt env result arm
trUnitCase _ _ _ _ _ = failM "unit case requires the exact wired scrutinee and a dead whole binder"

{- Note [Marked fixed-unit workers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A saturated call to the two-Bool unit worker can mark its first operand
for evaluation before entry. Represent that demand with an exhaustive
Bool case. Pass the selected constructor to the original worker value
slot. The source expression is evaluated once, and the second operand
stays lazy. The checked worker itself uses the same case at entry, with
the selected constructor substituted for its first parameter. A partial
or differently marked call lacks this entry rule.
-}

-- | Find the wired unit result under the native function binders.
returnsUnit :: R.Type -> Bool
returnsUnit t = case coreFullView t of
    R.FunTy _ _ _ _ r -> returnsUnit r
    R.ForAllTy _ _ r -> returnsUnit r
    R.DepFunTy _ _ r -> returnsUnit r
    r -> r `eqType` unboxedUnitTy

-- | Identify unit workers whose calls must preserve entry demand.
markedUnitWorker :: Id -> Bool
markedUnitWorker v = any isMarkedCbv (fromMaybe [] (idCbvMarks_maybe v)) && returnsUnit (idType v)

-- | The supported marked ABI has two ordinary Bool parameters and one mark.
fixedUnitWorker :: Id -> Bool
fixedUnitWorker v
    | Just [MarkedCbv] <- idCbvMarks_maybe v
    , idArity v == 2 && not (isJoinId v)
    , R.FunTy f _ p a rest <- coreFullView (idType v)
    , R.FunTy g _ q b result <- coreFullView rest =
        all (\flag -> trTermMode (Var.funTyTermMode flag) == ModeP) [f, g]
            && isManyTy p && isManyTy q
            && a `eqType` boolTy && b `eqType` boolTy && result `eqType` unboxedUnitTy
fixedUnitWorker _ = False

-- | Force the Bool before evaluating the unit branch at its selected constructor.
forceBoolUnit :: [Bnd] -> Expr -> (Expr -> Expr) -> M Expr
forceBoolUnit env scrut branch = do
    arms <- mapM (fmap branch . trExpr env . Core.Var . dataConWorkId) [falseDataCon, trueDataCon]
    pure (ECase TMultMany scrut (TPrim PUnit) arms)

-- | Preserve the entry demand in the standalone checked function body.
forceMarkedUnitEntry :: [Bnd] -> Id -> Expr -> M Expr
forceMarkedUnitEntry env v (ELam ModeP TMultMany a (ELam ModeP TMultMany b body))
    | fixedUnitWorker v = do
        let index = Succ Zero
            evaluated choice = shiftE index (substE index (termRepl choice) body)
        guarded <- forceBoolUnit env (EVar index) evaluated
        pure (ELam ModeP TMultMany a (ELam ModeP TMultMany b guarded))
forceMarkedUnitEntry _ _ _ = failM "marked unit worker requires the ordinary two-Bool ABI and a first-argument CBV mark"

-- | Translate the exact saturated marked call through its original value slot.
trMarkedUnitCall :: [Bnd] -> Id -> [Core.CoreExpr] -> M Expr
trMarkedUnitCall env worker [x, y]
    | fixedUnitWorker worker
    , all (not . Core.isTyCoArg) [x, y]
    , all (\arg -> exprType arg `eqType` boolTy) [x, y] = do
        f <- varRef env worker
        case f of
            EVar _ -> do
                chosen <- trExprAt env boolTy x
                payload <- trExprAt env boolTy y
                forceBoolUnit env chosen (\value -> EApp (EApp f value) payload)
            _ -> failM "marked unit call requires the original worker value slot"
trMarkedUnitCall _ _ _ = failM "marked unit worker requires a saturated call at its ordinary two-Bool ABI"

-- | Find the literal token, dead case binder and local nonrecursive worker.
localUnitCase :: Map.Map Name (Id, Core.CoreExpr, Bool) -> Core.CoreExpr -> Maybe (Core.CoreExpr, [Core.CoreExpr], Core.CoreExpr)
localUnitCase defs (Core.Case scrut b r [Core.Alt (Core.DataAlt dc) [] alt])
    | dc == unboxedUnitDataCon
    , isLocalId b && Var.isNonCoVarId b
    , idType b `eqType` unboxedUnitTy
    , not (b `elemVarSet` exprsFreeVars [Core.Type r, alt])
    , exprType alt `eqType` r
    , (Core.Var worker, args) <- Core.collectArgs scrut
    , token : ts <- reverse args
    , isUnitToken token && all Core.isTypeArg ts
    , Just (owner, rhs, False) <- Map.lookup (idName worker) defs
    , worker == owner && not (isJoinId owner)
    , idType owner `eqType` idType worker
    , exprType rhs `eqType` idType worker =
        Just (rhs, args, alt)
localUnitCase _ _ = Nothing

-- | Select the arm of the exact literal unit worker. See Note [Literal unit workers].
literalUnitCase :: Map.Map Name (Id, Core.CoreExpr, Bool) -> Core.CoreExpr -> Maybe Core.CoreExpr
literalUnitCase defs e
    | Just (Core.Lam index (Core.Lam token result), [Core.Type actual, _], alt) <- localUnitCase defs e
    , isTyVar index && typeKind actual `eqType` tyVarKind index
    , isLocalId token && Var.isNonCoVarId token
    , idType token `eqType` unboxedUnitTy
    , isUnitToken result =
        Just alt
literalUnitCase defs e@(Core.Case scrut _ _ _)
    | Just (Core.Lam token result, [_], alt) <- localUnitCase defs e
    , (Core.Var worker, _) <- Core.collectArgs scrut
    , Just (owner, _, _) <- Map.lookup (idName worker) defs
    , isNothing (idCbvMarks_maybe worker) && isNothing (idCbvMarks_maybe owner)
    , isLocalId token && Var.isNonCoVarId token
    , idType token `eqType` unboxedUnitTy
    , isUnitToken result =
        Just alt
literalUnitCase _ _ = Nothing

{- Note [Literal unit workers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Worker/wrapper can reduce a strict match on a nullary lifted constructor
with a constant result to a call of a worker on unboxed unit. The lifted
wrapper still matches its input before the worker call.

For an ordinary unit case, check the actual local nonrecursive worker.
It must bind one wired unit argument and return wired unit directly. The
polymorphic form also binds one type argument. The call must supply the
full argument list with wired unit as its value argument. The monomorphic
form has no call-by-value marks. Substituting these arguments leaves the
literal result unchanged.

Select the unique unit alternative only when its binder is dead. Translate
the arm in place so every enclosing match still demands its scrutinee.
The erased reduction for this shape is in DHCore.Dep.Logical.UnitWorker.
-}

-- | Reduce a specialized package wrapper's unit case only for a known literal result.
localUnitResult :: Map.Map Name (Id, Core.CoreExpr, Bool) -> Core.CoreExpr -> Core.CoreExpr
localUnitResult defs (Core.Lam b e) = Core.Lam b (localUnitResult defs e)
localUnitResult defs e
    | Just (rhs, args, alt) <- localUnitCase defs e
    , and (zipWith argumentFits args (applyTypeToArgHoles TySubst.emptySubst (exprType rhs) args))
    , isUnitToken (simpleOptExpr defaultSimpleOpts (Core.mkApps rhs args)) =
        alt
localUnitResult _ e = e

{- Note [Applications of existential combinators]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC can leave a partial application of an existential combinator in Core.
Instantiate its actual unfolding if the witness kind returns Type, or an
actual value argument can expose a supported lexical body. The caller
binds the free variables of the type arguments.
A callback can float to a nonrecursive local definition under a visibility
cast. Keep that cast while exposing its lambda. GHC substitutes the
arguments without capture. The kernel then checks the result.

A local package function can receive Type or a function kind as its
first type argument. These arguments have no ordinary object type.
Specialize the actual nonrecursive definition at that call. A function
parameter or a declaration without a local body keeps its ordinary
translation. GHC can compile a constant package wrapper to a strict
unit case. Remove that case only if its actual local worker reduces
the literal unit argument to the literal unit result.
-}

-- | Check each supplied argument against its instantiated native domain.
argumentFits :: Core.CoreExpr -> R.Type -> Bool
argumentFits (Core.Type t) hole = case coreFullView hole of
    R.ForAllTy _ (Bndr b _) _ -> isTyVar b && typeKind t `eqType` varType b
    _ -> False
argumentFits arg hole = case coreFullView hole of
    R.FunTy _ _ _ dom _ -> exprType arg `eqType` dom
    _ -> False

-- | Expose a floated callback while preserving its type and visibility cast.
exposeCallback :: Core.CoreExpr -> M Core.CoreExpr
exposeCallback (Core.Cast e co) = (\body -> Core.Cast body co) <$> exposeCallback e
exposeCallback e@Core.App{}
    | (Core.Var f, args) <- Core.collectArgs e
    , all Core.isTypeArg args
    , and (zipWith argumentFits args (applyTypeToArgHoles TySubst.emptySubst (idType f) args)) = do
        original <- exposeCallback (Core.Var f)
        case original of
            lam@Core.Lam{} ->
                let actual = simpleOptExpr defaultSimpleOpts (Core.mkApps lam args)
                 in pure (if exprType actual `eqType` exprType e then actual else e)
            _ -> pure e
exposeCallback e@(Core.Var v) = M $ \s ->
    let actual = case Map.lookup (idName v) (stLocalDefs s) of
            Just (_, rhs@Core.Lam{}, False) | exprType rhs `eqType` idType v -> rhs
            _ -> e
     in Right (actual, s)
exposeCallback e = pure e

-- | Instantiate a casted lambda at its real arguments inside the package opening.
simplifyCallback :: Core.CoreExpr -> Core.CoreExpr
simplifyCallback (Core.Lam b e) = Core.Lam b (simplifyCallback e)
simplifyCallback (Core.Unpack w p pkg b) = Core.Unpack w p pkg (simplifyCallback b)
simplifyCallback (Core.Pack schema w e) = Core.Pack schema w (simplifyCallback e)
simplifyCallback e@Core.App{}
    | (Core.Cast lam@Core.Lam{} co, args) <- Core.collectArgs e
    , Just (args', result) <- pushCoArgs co args =
        mkCastMCo (simpleOptExpr defaultSimpleOpts (Core.mkApps lam args')) result
simplifyCallback e = e

-- | Instantiate argument domains in one pass so dependent calls keep their expected types.
applyCoreArgs :: [Bnd] -> R.Type -> Expr -> [Core.CoreExpr] -> M Expr
applyCoreArgs env funTy acc args = do
    -- GHC can remove a reflexive cast before it exposes the next domain.
    -- Start from the original telescope if a later domain uses its evidence.
    original <-
        if any isEvidence args && hasEvidenceBinder args funTy
            then either (const Nothing) Just <$> tryM (trTy env funTy)
            else pure Nothing
    go original acc (zip args (applyTypeToArgHoles TySubst.emptySubst funTy args))
  where
    isEvidence Core.Coercion{} = True
    isEvidence _ = False
    hasEvidenceBinder [] _ = False
    hasEvidenceBinder (_ : rest) t = case coreFullView t of
        R.ForAllTy _ (Bndr v _) body -> isCoVar v || hasEvidenceBinder rest body
        R.FunTy _ _ _ _ body -> hasEvidenceBinder rest body
        R.DepFunTy _ _ body -> hasEvidenceBinder rest body
        R.DepDictTy _ body -> hasEvidenceBinder rest body
        _ -> False
    go _ f [] = pure f
    go domain f (arg@(source, _) : rest) = do
        plain <- apply f arg
        (applied, result) <- case (domain, plain, source) of
            (Just (TCoArr expectedL expectedR body), ECoApp _ evidence, Core.Coercion co) -> do
                let Pair left right = coercionKind co
                l <- trTy env left
                r <- trTy env right
                prefix <- bridge expectedL l
                suffix <- bridge r expectedR
                let rightProof = maybe evidence (CoTrans evidence) suffix
                    adjusted = maybe rightProof (\leftProof -> CoTrans leftProof rightProof) prefix
                pure (ECoApp f adjusted, Just (instCo body adjusted))
            (Just (TCoArrR _ _ body), ECoAppR _ evidence, _) -> pure (plain, Just (instRCo body evidence))
            (Just (TAll _ _ _ body), ETApp _ t, _) -> pure (plain, Just (instTy body t))
            (Just (TPi _ _ _ _ body), EApp _ e, _) -> pure (plain, Just (instTm body e))
            (Just (TArr _ _ _ _ body), EApp{}, _) -> pure (plain, Just body)
            (Just (TSizeArr _ body), ESizeOrdApp{}, _) -> pure (plain, Just body)
            (Just (TSizeArr _ body), ESizeSubApp{}, _) -> pure (plain, Just body)
            _ -> pure (plain, Nothing)
        go result applied rest
    bridge l r
        | l == r = pure Nothing
        | Just co <- bridgeCastTy l r = pure (Just co)
        | otherwise = failM "dependent coercion argument has incompatible endpoints"
    apply f (Core.Type t, _) = ETApp f <$> trTy env t
    apply f (Core.Coercion co, holeTy) = do
        predTy <- case coreFullView holeTy of
            R.FunTy _ _ _ a _ -> pure a
            R.ForAllTy _ (Bndr v _) _ | isCoVar v -> pure (varType v)
            _ -> failM ("coercion argument without an equality binder: " ++ pp holeTy)
        case getEqPredTys_maybe predTy of
            Just (role, l, r)
                | Pair l' r' <- coercionKind co
                , eqType l l' && eqType r r'
                , role == coercionRole co -> case role of
                    R.Nominal -> ECoApp f <$> trCo env co
                    R.Representational -> ECoAppR f <$> trRCo env co
                    R.Phantom -> failM "phantom coercion argument"
            _ -> failM ("coercion argument disagrees with its binder: " ++ pp co)
    apply f (a, holeTy) = case coreFullView holeTy of
        R.FunTy _ _ _ dom _
            | Size.isSizeOrdPredTy dom -> ESizeOrdApp f <$> trSizeOrdEv env a
            | Size.isSizeSubPredTy dom -> ESizeSubApp f <$> trSizeSubEv env a
            | otherwise -> EApp f <$> trExprAt env dom a
        R.DepFunTy _ b _ -> EApp f <$> trExprAt env (idType b) (nominalIndexCast a)
        R.DepDictTy b _ -> EApp f <$> trExprAt env (idType b) a
        _ -> EApp f <$> trExpr env a

{- Note [Retained arguments under a Sub cast]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC can pass a retained argument as @e |> Sub delta@, where @delta@ is
nominal. The type of the call then contains the index @e |> delta@. See
Note [Nominal native index casts] in GHC.Core of the compiler.

The kernel rule for a dependent application substitutes the argument
term into the result type. A representational cast 'ECastR' does not
give the index of GHC. Thus the importer gives the argument as the
nominal cast @ECast e delta@. Its type is the same, and the substituted
result type then agrees with the translation of @e |> delta@.

Recover @delta@ only with 'setNominalRole_maybe', as GHC does. Keep any
other representational cast.
-}

{- | Give a representational cast of a retained argument as a nominal cast.
See Note [Retained arguments under a Sub cast].
-}
nominalIndexCast :: Core.CoreExpr -> Core.CoreExpr
nominalIndexCast (Core.Cast e co)
    | coercionRole co == R.Representational
    , Just delta <- setNominalRole_maybe R.Representational co =
        Core.Cast e delta
nominalIndexCast e = e

-- | Split leading @forall@ type/coercion variables from a GHC type, discarding matchability flags.
splitForAllVars :: R.Type -> ([Var], R.Type)
splitForAllVars t =
    let (bs, body) = splitForAllTyCoVars t
     in (map snd bs, body)

-- | Whether a class-selector application instantiates a class parameter to a closed @Type@-returning kind.
isKindMaskedClassOp :: Class -> Id -> [Core.CoreExpr] -> Bool
isKindMaskedClassOp cls sel args =
    let tc = classTyCon cls
        (selTvs, bodyTy) = splitForAllVars (idType sel)
        tyArgs = [t | Core.Type t <- take (length selTvs) args]
     in length tyArgs == length selTvs && case splitFunPred bodyTy of
            Just (predTy, _) ->
                let subst = TySubst.zipTvSubst selTvs tyArgs
                 in case splitTyConApp_maybe (TySubst.substTy subst predTy) of
                        Just (tc', tcArgs) | tc' == tc -> any isJust (maskOf tc tcArgs)
                        _ -> False
            Nothing -> False

-- | Split the predicate and result type of a class selector body after peeling 'coreView'.
splitFunPred :: R.Type -> Maybe (R.Type, R.Type)
splitFunPred t
    | Just t' <- coreView t = splitFunPred t'
splitFunPred (R.FunTy _ _ _ a r) = Just (a, r)
splitFunPred _ = Nothing

-- | Translate a type-class method or superclass selector application into a single-alternative 'ECase'.
classOpApp :: [Bnd] -> Class -> Id -> [R.Type] -> [Core.CoreExpr] -> M Expr
classOpApp env cls sel tyArgs rest = do
    let tc = classTyCon cls
        (selTvs, bodyTy) = splitForAllVars (idType sel)
    supportedAlgTyCon tc
    dc <- case tyConDataCons tc of
        [dcon] -> pure dcon
        _ -> failM ("class without a single dictionary constructor: " ++ pp tc)
    valIdx <- case elemIndex (idName sel) (map idName (classAllSelIds cls)) of
        Just idx -> pure idx
        Nothing -> failM ("unknown class selector: " ++ pp sel)
    if length tyArgs < length selTvs
        then do
            unless (null rest) $
                failM ("class selector without all type arguments: " ++ pp sel)
            let (givenTvs, missing) = splitAt (length tyArgs) selTvs
                subst = TySubst.zipTvSubst givenTvs tyArgs
                eta e [] = classOpApp e cls sel (tyArgs ++ map R.TyVarTy missing) []
                eta e (tv : tvs) =
                    ETLam ModeP <$> trKind e (TySubst.substTy subst (tyVarKind tv)) <*> eta (BVar tv : e) tvs
            eta env missing
        else do
            unless (length tyArgs == length selTvs) $
                failM ("class selector with too many type arguments: " ++ pp sel)
            (predTy, resTy) <- case splitFunPred bodyTy of
                Just p -> pure p
                Nothing -> failM ("class selector without constraint arrow: " ++ pp sel)
            let subst = TySubst.zipTvSubst selTvs tyArgs
                predTy' = TySubst.substTy subst predTy
                resTy' = TySubst.substTy subst resTy
            tcArgs <- case splitTyConApp_maybe predTy' of
                Just (tc', as) | tc' == tc -> pure as
                _ -> failM ("class selector predicate mismatch: " ++ pp sel)
            let mask = maskOf tc tcArgs
            (_, declSlots) <- tyConInfoMasked tc mask
            slots <- trSlotsMasked declSlots mask dc
            unless (valIdx < length slots) $
                failM ("class selector index out of range: " ++ pp sel)
            case slots !! valIdx of
                SField _ _ -> pure ()
                _ -> failM ("non-value class selector outside case scrutinee: " ++ pp sel)
            slotArgs <- mapM (slotArgIn env) declSlots
            ts <- (slotArgs ++) <$> mapM (trTy env) (unmasked mask tcArgs)
            retTy <- trTy env resTy'
            case rest of
                [] -> do
                    dictTy <- trTy env predTy'
                    let ts1 = map (shiftTy 0) ts
                        ret1 = shiftTy 0 retTy
                        argEnv1 = Syn.tyArgs (revTys ts1)
                        ty = galtTy slots (slotFieldPis TMultMany slots argEnv1) argEnv1 ret1
                    alt <- selAlt dc slots ty (length slots - 1 - valIdx)
                    pure (ELam ModeP TMultMany dictTy (ECase TMultMany (EVar 0) ret1 [alt]))
                dict : more
                    | not (isTyOrCoArg dict) -> do
                        dict' <- trExpr env dict
                        let argEnv = Syn.tyArgs (revTys ts)
                            ty = galtTy slots (slotFieldPis TMultMany slots argEnv) argEnv retTy
                        alt <- selAlt dc slots ty (length slots - 1 - valIdx)
                        applyCoreArgs env resTy' (ECase TMultMany dict' retTy [alt]) more
                _ -> failM ("unexpected type or coercion argument to class selector: " ++ pp sel)
  where
    isTyOrCoArg Core.Type{} = True
    isTyOrCoArg Core.Coercion{} = True
    isTyOrCoArg _ = False

-- | Single-alternative lambda spine selecting slot @idx@ (measured from the innermost binder).
selAlt :: DataCon -> [Slot] -> Ty -> Int -> M Expr
selAlt _ [] _ idx = pure (EVar (nat idx))
selAlt dc (SEx _ : ss) (TAll ModeP (TTm (EMatch Unmatchable)) kd b) idx = ETLam ModeP kd <$> selAlt dc ss b idx
selAlt dc (SEq _ : ss) (TCoArr t1 t2 b) idx = ECoLam t1 t2 <$> selAlt dc ss b idx
selAlt dc (SEqR _ : ss) (TCoArrR t1 t2 b) idx = ECoLamR t1 t2 <$> selAlt dc ss b idx
selAlt dc (SField _ _ : ss) (TArr ModeP (TTm (EMatch Unmatchable)) mp a b) idx = ELam ModeP mp a <$> selAlt dc ss (shiftTy 0 b) idx
selAlt dc (SField _ _ : ss) (TPi ModeP Required mp a b) idx = ELamR ModeP Required mp a <$> selAlt dc ss b idx
selAlt dc _ _ _ = failM ("importer bug: class selector alternative does not match class: " ++ pp dc)

-- | Single-alternative lambda spine binding slot @target@ to @b@ and translating @rhs@.
selBindAlt :: [Bnd] -> DataCon -> [Slot] -> Ty -> Int -> Var -> Core.CoreExpr -> M Expr
selBindAlt env _ [] _ _ _ rhs = trExpr env rhs
selBindAlt env dc (s : ss) ty target b rhs =
    let env' = (if target == 0 then BVar b else BAnon) : env
        next = selBindAlt env' dc ss
     in case (s, ty) of
            (SEx _, TAll ModeP (TTm (EMatch Unmatchable)) kd t) -> ETLam ModeP kd <$> next t (target - 1) b rhs
            (SEq _, TCoArr t1 t2 t) -> ECoLam t1 t2 <$> next t (target - 1) b rhs
            (SEqR _, TCoArrR t1 t2 t) -> ECoLamR t1 t2 <$> next t (target - 1) b rhs
            (SField _ _, TArr ModeP (TTm (EMatch Unmatchable)) mp a t) -> ELam ModeP mp a <$> next (shiftTy 0 t) (target - 1) b rhs
            (SField _ _, TPi ModeP Required mp a t) -> ELamR ModeP Required mp a <$> next t (target - 1) b rhs
            _ -> failM ("importer bug: equality selector alternative does not match class: " ++ pp dc)

{- | Translate an application of a constructor worker: the parameter types
and any leading existential types, then the arguments of the telescope in
its order (a type at an interleaved existential slot, a coercion at an
equation slot, a value at a field slot).
-}
workerApp :: [Bnd] -> DataCon -> [R.Type] -> [Core.CoreExpr] -> M Expr
workerApp env dc tyArgs args
    | dc == tupleDataCon Unboxed 1 = case (tyArgs, args) of
        ([rep, field], [payload])
            | rep `eqType` liftedRepTy && isLiftedTypeKind (typeKind field)
            , not (Core.isTyCoArg payload) && exprType payload `eqType` field -> ESolo <$> trExprAt env field payload
        _ -> failM "Solo# constructor requires one lifted component with its exact type"
    | Just flag <- matchLiteral dc =
        if null tyArgs && null args then pure (EMatch flag) else failM ("applied Matchability constructor: " ++ pp dc)
    | dc == oneDataCon =
        if null tyArgs && null args then pure EMultOne else failM ("applied Multiplicity constructor: " ++ pp dc)
    | dc == manyDataCon =
        if null tyArgs && null args then pure EMultMany else failM ("applied Multiplicity constructor: " ++ pp dc)
    | dc == eqDataCon = case tyArgs of
        [kGhc, t1, t2] -> do
            let mask = maskOf eqTyCon [kGhc, t1, t2]
            (d, _) <- tyConInfoMasked eqTyCon mask
            ts' <- mapM (trTy env) (unmasked mask [kGhc, t1, t2])
            t1' <- trTy env t1
            t2' <- trTy env t2
            case args of
                [Core.Coercion co] -> do
                    co' <- trCo env co
                    pure (ECon (nat d) 0 ts' [TagCo] [] [RANom co'] [])
                [] ->
                    pure (ECoLam t1' t2' (ECon (nat d) 0 (map (shiftTy 0) ts') [TagCo] [] [RANom (CoVar 0)] []))
                _ -> failM ("boxed equality constructor with unexpected arguments: " ++ pp dc)
        _ -> failM ("boxed equality constructor without kind and type arguments: " ++ pp dc)
    | isNewTyCon (dataConTyCon dc) = newtypeConApp env dc tyArgs args
    | otherwise = do
        let (univ, _, _, _, _, _) = dataConFullSig dc
            allTvs = univ ++ takeWhile isTyVar (dataConExTyCoVars dc)
            tc = dataConTyCon dc
        if length tyArgs < length allTvs
            then do
                unless (null args) $
                    failM ("constructor without all type arguments: " ++ pp dc)
                let (givenTvs, missing) = splitAt (length tyArgs) allTvs
                    subst = TySubst.zipTvSubst givenTvs tyArgs
                    eta e [] = workerApp e dc (tyArgs ++ map R.TyVarTy missing) []
                    eta e (tv : tvs) =
                        ETLam ModeP <$> trKind e (TySubst.substTy subst (tyVarKind tv)) <*> eta (BVar tv : e) tvs
                eta env missing
            else do
                unless (length tyArgs == length allTvs) $
                    failM ("constructor with too many type arguments: " ++ pp dc)
                let mask = maskOf tc (take (length univ) tyArgs)
                (d, declSlots) <- tyConInfoMasked tc mask
                layout <- checkedScalarLayout mask dc
                slots <- trWorkerSlotsMasked declSlots mask dc layout
                computed <- if null layout then pure [] else checkUnpackedWorkerArgs env dc layout tyArgs args
                let (params, existentials) = splitAt (length univ) tyArgs
                slotArgs <- mapM (slotArgIn env) declSlots
                ts <- (slotArgs ++) <$> mapM (trTy env) (unmasked mask params)
                xs <- mapM (trTy env) existentials
                (xsTele, kos, es) <- takeSlotArgs dc env slots (Syn.tyArgs (revTys ts)) xs False 0 args
                case layout of
                    [] -> trConAppWithTail dc mask (ts ++ xs) xsTele kos es []
                    _ -> observeComputedWorkerArgs env dc d ts slots args es computed

{- Note [Computed Int worker fields]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A saturated IntAddOp on ready Int# arguments is total and pure. The
operands of a nested addition must satisfy the same check. Only then
can we bind the result before the lifted worker-field demands. In
particular, the translation does not move a Core case, an arbitrary
unlifted computation, or a programmatic thunk to that position.
-}

-- | Check exact arity and argument types. Return the slots whose addition must
-- be evaluated before the worker gets its primitive argument.
-- See Note [Computed Int worker fields].
checkUnpackedWorkerArgs :: [Bnd] -> DataCon -> [(Int, ScalarBox)] -> [R.Type] -> [Core.CoreExpr] -> M [Int]
checkUnpackedWorkerArgs env dc layout tyArgs args = do
    inType <- M (\st -> Right (stInType st, st))
    let rep = dataConRepArgTys dc
        subst = TySubst.zipTvSubst (dataConUnivTyVars dc) tyArgs
        fits a field = exprType a `eqType` TySubst.substTy subst (R.scaledThing field)
    when inType $ failM ("scalar worker is only supported in ordinary Core: " ++ pp dc)
    unless (length args == length rep && and (zipWith fits args rep)) $
        failM ("scalar worker arguments disagree with the representation: " ++ pp dc)
    fmap catMaybes . forM layout $ \(pos, scalar) -> do
        let (_, primitive, _, litType) = scalarBoxInfo scalar
        case args !! pos of
            Core.Lit (LitNumber actual _) | actual == litType -> pure Nothing
            Core.Var v | Just (_, BPrimVar bound) <- bndOf v env, idType v `eqType` idType bound -> pure Nothing
            e | litType == LitNumInt, isReadyAddition e -> pure (Just pos)
            _ -> failM ("scalar worker requires an observed " ++ pp primitive ++ " argument: " ++ pp dc)
  where
    isReadyAddition e = case Core.collectArgs e of
        (Core.Var f, [a, b]) | f == primOpId IntAddOp -> ready a && ready b
        _ -> False
    ready e = case e of
        Core.Lit (LitNumber LitNumInt _) -> True
        Core.Var v | Just (_, BPrimVar bound) <- bndOf v env -> idType v `eqType` idType bound && idType v `eqType` intPrimTy
        _ -> isReadyAddition e

-- | Make the Core argument evaluation explicit. Its branch binds a ready
-- primitive result. The subsequent lifted worker-field demands keep their order.
observeComputedWorkerArgs :: [Bnd] -> DataCon -> Int -> [Ty] -> [Slot] -> [Core.CoreExpr] -> [Expr] -> [Int] -> M Expr
observeComputedWorkerArgs env dc decl params slots args fields computed =
    case computed of
        [] -> forceUnpackedWorkerFields env dc decl params slots args fields
        i : rest -> case drop i fields of
            (e@EIntAdd{} : _) -> do
                let result = tConApp (nat decl) params
                    params' = map (shiftTy Zero) params
                    fields' = [if j == i then EVar Zero else shiftE Zero field | (j, field) <- zip [0 ..] fields]
                ECaseLit e result [] [] <$> observeComputedWorkerArgs (BAnon : env) dc decl params' slots args fields' rest
            _ -> failM ("checked addition changed shape in scalar worker argument: " ++ pp dc)

{- | Expose the strict lifted worker demands that GHC inserts at STG.
The primitive arguments are already observed. Lazy fields stay lazy.
Bind each lifted operand once so the case and the constructor share it.
-}
forceUnpackedWorkerFields :: [Bnd] -> DataCon -> Int -> [Ty] -> [Slot] -> [Core.CoreExpr] -> [Expr] -> M Expr
forceUnpackedWorkerFields env dc d params slots args fields = do
    let marks = dataConRepStrictness dc
        forced =
            [ (i, exprType arg)
            | (i, (arg, mark)) <- zip [0 ..] (zip args marks)
            , isMarkedStrict mark
            , isLiftedTypeKind (typeKind (exprType arg))
            ]
    unless (length marks == length args && length fields == length args) $
        failM ("scalar worker strict fields disagree with its arity: " ++ pp dc)
    forceFields env params fields forced
  where
    forceFields _ ts es [] =
        pure (ECon (nat d) (nat (dataConTag dc - 1)) ts (slotOrder slots) [] [] es)
    forceFields scope ts es ((pos, t) : more) = do
        (tc, tyArgs) <- case splitTyConApp_maybe t of
            Just pair -> pure pair
            Nothing -> failM ("strict worker field has no concrete datatype: " ++ pp t)
        supportedAlgTyCon tc
        let mask = maskOf tc tyArgs
        (fieldDecl, fieldSlots) <- tyConInfoMasked tc mask
        decl <- M (\st -> Right (Map.lookup fieldDecl (stDecls st), st))
        cons <- case decl of
            Just (MkDecl _ cs) | not (null cs) -> pure cs
            _ -> failM ("strict worker field lacks a concrete constructor telescope: " ++ pp t)
        fieldTy <- trLiftedTy scope t
        let inner = BAnon : scope
            ts' = map (shiftTy Zero) ts
            r = tConApp (nat d) ts'
            es' = [if i == pos then EVar Zero else shiftE Zero e | (i, e) <- zip [0 ..] es]
        cont <- forceFields inner ts' es' more
        slotArgs <- mapM (slotArgIn inner) fieldSlots
        fieldParams <- (slotArgs ++) <$> mapM (trTy inner) (unmasked mask tyArgs)
        let argEnv = Syn.tyArgs (revTys fieldParams)
        alts <- forM (zip (tyConDataCons tc) cons) $ \(con, MkCon ss) ->
            let ty = galtTy ss (slotFieldPis TMultMany ss argEnv) argEnv r
             in defaultAlt inner con ss ty $ \extended ->
                    pure (iterate (shiftE Zero) cont !! (length extended - length inner))
        pure (ELet TMultMany fieldTy (es !! pos) (ECase TMultMany (EVar Zero) r alts))

-- | Translate a newtype constructor application (saturated or partial) into 'ECastR' with 'RCoSym' 'RCoNew'.
newtypeConApp :: [Bnd] -> DataCon -> [R.Type] -> [Core.CoreExpr] -> M Expr
newtypeConApp env dc tyArgs args = do
    let tc = dataConTyCon dc
        tvs = tyConTyVars tc
    supportedTyCon tc
    when (length tyArgs > length tvs) $
        failM ("newtype constructor with invalid type argument count: " ++ pp dc)
    let missingTvs = drop (length tyArgs) tvs
        nMissing = length missingTvs
        allGhcTys = tyArgs ++ map R.TyVarTy missingTvs
        mask = maskOf tc allGhcTys
        kSubst = maskSubst mask tvs
        givenValTys = unmasked (take (length tyArgs) mask) tyArgs
    (d, declSlots) <- tyConInfoMasked tc mask
    let tyEnv = foldl (\e tv -> BVar tv : e) env missingTvs
    unless (null missingTvs || null args) $ failM ("newtype constructor with missing type arguments: " ++ pp dc)
    slotTys <- mapM (slotArgIn env) declSlots
    tsGiven <- mapM (trTy env) givenValTys
    let tsFull = slotTys ++ tsGiven
        tsShifted = map (shiftTyN nMissing) tsFull ++ [TVar (nat i) | i <- reverse [0 .. nMissing - 1]]
    body <- case args of
        [a] -> do
            e <- trExpr env a
            pure (ECastR e (RCoSym (RCoNew (nat d) tsFull)))
        [] -> do
            repTy <- trTy tyEnv (newTyConInstRhs tc allGhcTys)
            mp <- case dataConOrigArgTys dc of
                [scaled] -> trMultTy tyEnv (TySubst.substTy (TySubst.zipTvSubst tvs allGhcTys) (R.scaledMult scaled))
                _ -> pure TMultMany
            pure (ELam ModeP mp repTy (ECastR (EVar 0) (RCoSym (RCoNew (nat d) (map (shiftTy 0) tsShifted)))))
        _ -> failM ("newtype constructor with too many arguments: " ++ pp dc)
    let eta _ [] = pure body
        eta e (tv : rest) = ETLam ModeP <$> trKind e (TySubst.substTy kSubst (tyVarKind tv)) <*> eta (BVar tv : e) rest
    eta env missingTvs

-- | Bridge cast-proof differences on either endpoint of a nominal coercion argument.
bridgeCoEnds :: Ty -> Ty -> Ty -> Ty -> Co -> Co
bridgeCoEnds expL expR gotL gotR ko0 =
    let addL c = case (expL == gotL, bridgeCastTy expL gotL) of
            (False, Just brL) -> case c of CoRefl _ -> brL; _ -> CoTrans brL c
            _ -> c
        addR c = case (gotR == expR, bridgeCastTy gotR expR) of
            (False, Just brR) -> case c of CoRefl _ -> brR; _ -> CoTrans c brR
            _ -> c
     in addR (addL ko0)

{- | Consume the supplied telescope in source order. The parameter environment
contains the parameters, existential witnesses, nominal equality coercions,
and earlier retained fields. It gives the field type before GHC simplifies
applications of a casted witness.
-}
takeSlotArgs :: DataCon -> [Bnd] -> [Slot] -> [Arg] -> [Ty] -> Bool -> Int -> [Core.CoreExpr] -> M ([Ty], [RArg], [Expr])
takeSlotArgs dc env slots params lead synthAtEnd nSynth = go params lead 0 slots
  where
    totalEq = length [() | SEq _ <- slots]
    synthFrom = totalEq - nSynth
    isSynth ie
        | synthAtEnd = ie >= synthFrom
        | otherwise = ie < nSynth
    go _ _ _ [] [] = pure ([], [], [])
    go _ _ _ [] _ = failM ("constructor with too many arguments: " ++ pp dc)
    go ts (x : xs) ie (SEx _ : ss) as = go (ArgTy x : ts) xs ie ss as
    go ts [] ie (SEx _ : ss) as = case as of
        Core.Type t : as' -> do
            x <- trTy env t
            (xs, kos, es) <- go (ArgTy x : ts) [] ie ss as'
            pure (x : xs, kos, es)
        [] -> pure ([], [], [])
        _ -> failM ("expected a type argument in constructor telescope: " ++ pp dc)
    go ts xs ie (SEq (MkEqn l r) : ss) as
        | isSynth ie = do
            let expL = substParamsD Zero ts l
                expR = substParamsD Zero ts r
            ko <-
                if expL == expR
                    then pure (CoRefl expL)
                    else case bridgeCastTy expL expR of
                        Just br -> pure br
                        Nothing -> failM ("wrapper equation is not reflexive: " ++ pp dc)
            (ys, kos, es) <- go (ArgCo ko : ts) xs (ie + 1) ss as
            pure (ys, RANom ko : kos, es)
        | otherwise = case as of
            Core.Coercion co : as' -> do
                ko0 <- trCo env co
                let Pair gotLGhc gotRGhc = coercionKind co
                gotL <- trTy env gotLGhc
                gotR <- trTy env gotRGhc
                let expL = substParamsD Zero ts l
                    expR = substParamsD Zero ts r
                    ko = bridgeCoEnds expL expR gotL gotR ko0
                (ys, kos, es) <- go (ArgCo ko : ts) xs (ie + 1) ss as'
                pure (ys, RANom ko : kos, es)
            [] -> pure ([], [], [])
            _ -> failM ("expected a coercion argument in constructor telescope: " ++ pp dc)
    go ts xs ie (SEqR _ : ss) as = case as of
        Core.Coercion co : more | coercionRole co == R.Representational -> do
            r <- trRCo env co
            (ys, kos, es) <- go ts xs ie ss more
            pure (ys, RARep r : kos, es)
        [] -> pure ([], [], [])
        _ -> failM ("expected representational evidence in constructor: " ++ pp dc)
    go ts xs ie (SSizeOrd{} : ss) as = case as of
        a : as' -> do
            ev <- trSizeOrdEv env a
            (ys, kos, es) <- go ts xs ie ss as'
            pure (ys, RASizeOrd ev : kos, es)
        [] -> pure ([], [], [])
    go ts xs ie (slot : ss) as = case as of
        [] -> pure ([], [], [])
        Core.Type _ : _ -> failM ("unexpected type argument in constructor telescope: " ++ pp dc)
        Core.Coercion _ : _ -> failM ("unexpected coercion argument in constructor telescope: " ++ pp dc)
        a : as' -> do
            original <- trExpr env a
            let field t = case substParamsD Zero ts t of
                    target@(TApp TCast{} _) -> do
                        source <- trTy env (exprType a)
                        if source == target
                            then pure original
                            else case bridgeCastTy source target of
                                Just evidence -> pure (ECast original evidence)
                                Nothing -> failM ("no conversion for constructor field at a casted witness: " ++ pp dc)
                    target -> do
                        source <- trTy env (exprType a)
                        if source == target
                            then pure original
                            else case bridgeSubMultTy source target of
                                Just smc -> pure (ESubMult original smc)
                                Nothing -> pure original
            (e, next) <- case slot of
                SPrimField _ -> pure (original, ts)
                SField _ t -> do e <- field t; pure (e, ArgTy (reflect e) : ts)
            (ys, kos, es) <- go next xs ie ss as'
            pure (ys, kos, e : es)

{- | Translate an application of a constructor wrapper (@$WVCons@). It takes
the type variables of the source signature. The worker gets the parameter
types from the equation spec, and a reflexive coercion for each equation.
-}
wrapperApp :: [Bnd] -> DataCon -> [R.Type] -> [Core.CoreExpr] -> M Expr
wrapperApp env dc tyArgs args
    | Just flag <- matchLiteral dc =
        if null tyArgs && null args then pure (EMatch flag) else failM ("applied Matchability constructor: " ++ pp dc)
    | dc == oneDataCon =
        if null tyArgs && null args then pure EMultOne else failM ("applied Multiplicity constructor: " ++ pp dc)
    | dc == manyDataCon =
        if null tyArgs && null args then pure EMultMany else failM ("applied Multiplicity constructor: " ++ pp dc)
    | isNewTyCon (dataConTyCon dc) = newtypeConApp env dc tyArgs args
    | length tyArgs < length (dataConUserTyVars dc) = do
        unless (null args) $
            failM ("constructor wrapper without all type arguments: " ++ pp dc)
        let (givenTvs, missing) = splitAt (length tyArgs) (dataConUserTyVars dc)
            subst = TySubst.zipTvSubst givenTvs tyArgs
            eta e [] = wrapperApp e dc (tyArgs ++ map R.TyVarTy missing) []
            eta e (tv : tvs) = ETLam ModeP <$> trKind e (TySubst.substTy subst (tyVarKind tv)) <*> eta (BVar tv : e) tvs
        eta env missing
    | let mask = maskOf (dataConTyCon dc) tyArgs
    , not (null (unpackedLiftedFields mask dc)) = do
        layout <- checkedScalarLayout mask dc
        importScalarWrapper env dc layout tyArgs args
    | otherwise = do
        let (univ, exs, eqSpec, theta, _, _) = dataConFullSig dc
            user = dataConUserTyVars dc
            rbs = dataConRepArgBinders dc
            thetaValCount = length [() | p <- theta, isNothing (getEqPredTys_maybe p) && not (Size.isSizePredTy p)]
            valArgs = drop thetaValCount [a | a <- args, not (isTyOrCoArg a)]
        unless (length tyArgs == length user) $
            failM ("constructor wrapper without all type arguments: " ++ pp dc)
        retPairs <- sequence [(\e -> (rb, e)) <$> trExpr env a | (Just rb, a) <- zip rbs valArgs]
        let subst = TySubst.zipTvSubst user tyArgs
            param tv = case find ((== tv) . eqSpecTyVar) eqSpec of
                Just eq -> TySubst.substTy subst (eqSpecType eq)
                Nothing -> TySubst.substTy subst (R.TyVarTy tv)
            workerTys = map param univ ++ map (TySubst.substTy subst . R.TyVarTy) exs
            (univTys, exTys) = splitAt (length univ) workerTys
            mask = maskOf (dataConTyCon dc) univTys
        (_, declSlots) <- tyConInfoMasked (dataConTyCon dc) mask
        slotArgs <- mapM (slotArgIn env) declSlots
        tys <- mapM (trTySubstRet env retPairs) (unmasked mask univTys ++ exTys)
        slots <- trSlotsMasked declSlots mask dc
        let (ts0, xs) = splitAt (length (filter isNothing mask)) tys
            ts = slotArgs ++ ts0
            nWrapperEqs = case dataConGadtProof_maybe dc of
                Just (cvs, fs) -> length cvs + length fs
                Nothing -> case dataConRetainedResultProofs dc of
                    [] -> length eqSpec
                    rps -> length rps
        (xsTele, kos, es) <- takeSlotArgs dc env slots (Syn.tyArgs (revTys ts)) xs (retainedTele dc) nWrapperEqs args
        let totalEq = length [() | SEq _ <- slots]
        tailKos <-
            if retainedTele dc
                && isNothing (dataConGadtProof_maybe dc)
                && null (dataConRetainedResultProofs dc)
                && not (null eqSpec)
                && length [() | RANom _ <- kos] + length eqSpec == totalEq
                then mapM (fmap CoRefl . trTySubstRet env retPairs . TySubst.substTy subst . eqSpecType) eqSpec
                else pure []
        unless (not (retainedTele dc) || nWrapperEqs == 0 || length [() | RANom _ <- kos] + length tailKos == totalEq) $
            failM ("constructor wrapper without all arguments: " ++ pp dc)
        trConAppWithTail dc mask (slotArgs ++ tys) xsTele kos es tailKos
  where
    isTyOrCoArg Core.Type{} = True
    isTyOrCoArg Core.Coercion{} = True
    isTyOrCoArg _ = False

{- | Retain the checked wrapper's cases and all term arguments.
Specialize only the type binders so the worker path sees the lifted field types.
-}
importScalarWrapper :: [Bnd] -> DataCon -> [(Int, ScalarBox)] -> [R.Type] -> [Core.CoreExpr] -> M Expr
importScalarWrapper env dc layout tyArgs args = do
    wrapper <- maybe (failM ("missing scalar constructor wrapper: " ++ pp dc)) pure (dataConWrapId_maybe dc)
    template <- lookupExtUnfolding wrapper >>= maybe (failM ("missing scalar wrapper unfolding: " ++ pp dc)) pure
    let (binders, body) = Core.collectBinders template
        (typeBinders, valueBinders) = span isTyVar binders
    unless
        ( length typeBinders == length tyArgs
            && length args <= length valueBinders
            && length valueBinders == dataConSourceArity dc
            && all Var.isNonCoVarId valueBinders
            && length binders == length (nub binders)
            && exprType template `eqType` idType wrapper
            && scalarWrapperMatches dc layout typeBinders valueBinders body
        )
        (failM ("scalar wrapper disagrees with its worker: " ++ pp dc))
    let termLam = Core.mkLams valueBinders body
        scope = mkInScopeSet (exprsFreeVars (template : map Core.Type tyArgs ++ args))
        substitutions = zip typeBinders (map Core.Type tyArgs)
        specialized = CoreSubst.substExpr (CoreSubst.mkOpenSubst scope substitutions) termLam
    trExpr env (Core.mkApps specialized args)

-- | Check the ordered wrapper cases and the terminal worker application.
scalarWrapperMatches :: DataCon -> [(Int, ScalarBox)] -> [Var] -> [Id] -> Core.CoreExpr -> Bool
scalarWrapperMatches dc layout typeBinders valueBinders body =
    isJust (go layout (valueBinders ++ typeBinders) valueBinders body)
  where
    go [] _ fields rhs = do
        (Core.Var worker, actual) <- pure (Core.collectArgs rhs)
        let (typeArgs, valueArgs) = splitAt (length typeBinders) actual
        guard (worker == dataConWorkId dc)
        guard (length typeArgs == length typeBinders && and (zipWith sameTypeArg typeBinders typeArgs))
        guard (length fields == length valueArgs && and (zipWith sameVar fields valueArgs))
    go ((pos, scalar) : more) scope fields rhs = do
        (before, box : after) <- pure (splitAt pos fields)
        (boxed, aliases, rest) <- case scalar of
            NewtypeInt tc -> do
                Core.Let (Core.NonRec alias (Core.Cast var co)) inside <- pure rhs
                guard (sameVar box var && intUnpackNewtype (idType box) co == Just tc)
                guard (Var.isNonCoVarId alias)
                pure (alias, [alias], inside)
            _ -> pure (box, [], rhs)
        Core.Case var whole _ [Core.Alt (Core.DataAlt ctor) [raw] next] <- pure rest
        let (expected, primitive, _, _) = scalarBoxInfo scalar
            boxedTy = R.TyConApp (dataConTyCon expected) []
        guard (sameVar boxed var && ctor == expected)
        guard (Var.isNonCoVarId whole && idType boxed `eqType` boxedTy && idType whole `eqType` boxedTy)
        guard (Var.isNonCoVarId raw && idType raw `eqType` R.TyConApp primitive [])
        -- GHC may reuse the scrutinee Id as the case binder.
        let newBinders = raw : if whole == boxed then aliases else whole : aliases
        guard (length newBinders == length (nub newBinders) && all (`notElem` scope) newBinders)
        go more (newBinders ++ scope) (before ++ raw : after) next
    sameTypeArg tv (Core.Type t) = t `eqType` R.TyVarTy tv
    sameTypeArg _ _ = False
    sameVar v (Core.Var w) = v == w && idType v `eqType` idType w
    sameVar _ _ = False

{- | Translate a GHC type while substituting supplied retained field binders
by their translated argument expressions via 'termRepl'.
-}
trTySubstRet :: [Bnd] -> [(Var, Expr)] -> R.Type -> M Ty
trTySubstRet env retPairs ty = do
    t <- trTy (map (BVar . fst) retPairs ++ env) ty
    pure (applyRets (map snd retPairs) t)
  where
    applyRets [] u = u
    applyRets (e : es) u =
        let e' = iterate (shiftE 0) e !! length es
         in applyRets es (substTy 0 (termRepl e') u)

-- | Build a saturated or partially applied constructor with its trailing wrapper equations.
trConAppWithTail :: DataCon -> [Maybe R.Type] -> [Ty] -> [Ty] -> [RArg] -> [Expr] -> [Co] -> M Expr
trConAppWithTail dc mask tys xsTele kos es tailKos = do
    let tc = dataConTyCon dc
    supportedAlgTyCon tc
    (d, declSlots) <- tyConInfoMasked tc mask
    let nParams = length declSlots + length (filter isNothing mask)
    slots <- trSlotsMasked declSlots mask dc
    let (ts, xsLead) = splitAt nParams tys
        xs = xsLead ++ xsTele
        (pfx, remSlots0) = splitSlots slots (length xs) (length kos) (length es)
        nTail = length tailKos
        (remSlots, tailSlots) = splitAt (length remSlots0 - nTail) remSlots0
        isEqSlot (SEq _) = True
        isEqSlot _ = False
    when (any isPrimSlot remSlots) $ failM ("unsaturated primitive constructor field: " ++ pp dc)
    unless (nTail <= length remSlots0 && all isEqSlot tailSlots) $
        failM ("importer bug: trailing wrapper equations do not match telescope: " ++ pp dc)
    let m = length remSlots
        shifted :: (Int -> a -> a) -> a -> a
        shifted f x = iterate (f 0) x !! m
        fullEnv = envTysFrom (Syn.tyArgs (revTys ts)) pfx xs kos es
        gty = galtTy remSlots (slotFieldPis TMultOne remSlots fullEnv) fullEnv (tConApp (nat d) ts)
        posOf i = nat (m - 1 - i)
        fillXs = [TVar (posOf i) | (i, SEx _) <- zip [0 ..] remSlots]
        fillKos =
            concat
                [ case s of
                    SEq _ -> [RANom (CoVar (posOf i))]
                    SEqR _ -> [RARep (RCoVar (posOf i))]
                    SSizeOrd{} -> [RASizeOrd (SOrdVar (posOf i))]
                    _ -> []
                | (i, s) <- zip [0 ..] remSlots
                ]
        fillEs = [EVar (posOf i) | (i, s) <- zip [0 ..] remSlots, isField s]
        isField (SField _ _) = True
        isField _ = False
        con =
            ECon
                (nat d)
                (nat (dataConTag dc - 1))
                (map (shifted (shiftTy . nat)) ts)
                (slotOrder slots)
                (map (shifted (shiftTy . nat)) xs ++ fillXs)
                (map (shifted (shiftRArg . nat)) kos ++ fillKos ++ map (RANom . shifted (shiftCo . nat)) tailKos)
                (map (shifted (shiftE . nat)) es ++ fillEs)
    teleLams dc remSlots gty con

-- | Primitive fields require a supplied operand.
isPrimSlot :: Slot -> Bool
isPrimSlot (SPrimField _) = True
isPrimSlot _ = False

-- | The prefix of a telescope consumed by the given types, coercions and fields.
splitSlots :: [Slot] -> Int -> Int -> Int -> ([Slot], [Slot])
splitSlots [] _ _ _ = ([], [])
splitSlots slots@(s@(SEx _) : ss) nx nk ne
    | nx > 0 = let (a, b) = splitSlots ss (nx - 1) nk ne in (s : a, b)
    | otherwise = ([], slots)
splitSlots slots@(s@(SEq _) : ss) nx nk ne
    | nk > 0 = let (a, b) = splitSlots ss nx (nk - 1) ne in (s : a, b)
    | otherwise = ([], slots)
splitSlots slots@(s@(SEqR _) : ss) nx nk ne
    | nk > 0 = let (a, b) = splitSlots ss nx (nk - 1) ne in (s : a, b)
    | otherwise = ([], slots)
splitSlots slots@(s@(SSizeOrd{}) : ss) nx nk ne
    | nk > 0 = let (a, b) = splitSlots ss nx (nk - 1) ne in (s : a, b)
    | otherwise = ([], slots)
splitSlots slots@(s : ss) nx nk ne
    | ne > 0 = let (a, b) = splitSlots ss nx nk (ne - 1) in (s : a, b)
    | otherwise = ([], slots)

{- | Lambdas over the remaining slots of a partial retained application.
'TArr' does not bind a variable in 'Ty', while 'ELam' binds index 0 in
'Expr', so an 'SField' slot shifts the remaining type @b@ under the
binder.
-}
teleLams :: DataCon -> [Slot] -> Ty -> Expr -> M Expr
teleLams _ [] _ e = pure e
teleLams dc (SEx _ : ss) (TAll ModeP (TTm (EMatch Unmatchable)) kd b) e = ETLam ModeP kd <$> teleLams dc ss b e
teleLams dc (SEq _ : ss) (TCoArr t1 t2 b) e = ECoLam t1 t2 <$> teleLams dc ss b e
teleLams dc (SEqR _ : ss) (TCoArrR t1 t2 b) e = ECoLamR t1 t2 <$> teleLams dc ss b e
teleLams dc (SSizeOrd{} : ss) (TSizeArr p b) e = ESizeOrdLam p <$> teleLams dc ss (shiftTy 0 b) e
teleLams dc (SField _ _ : ss) (TArr ModeP (TTm (EMatch Unmatchable)) mp a b) e = ELam ModeP mp a <$> teleLams dc ss (shiftTy 0 b) e
teleLams dc (SField _ _ : ss) (TPi ModeP Required mp a b) e = ELamR ModeP Required mp a <$> teleLams dc ss b e
teleLams dc _ _ _ = failM ("importer bug: a partial application does not match its telescope: " ++ pp dc)

-- | Compute the telescope-scoped field multiplicities of a constructor match with scrutinee multiplicity @q@.
slotFieldPis :: Ty -> [Slot] -> [Arg] -> [Ty]
slotFieldPis _ [] _ = []
slotFieldPis q (SEx _ : slots) argEnv =
    slotFieldPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero argEnv)
slotFieldPis q (SEq _ : slots) argEnv =
    slotFieldPis (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero argEnv)
slotFieldPis q (SEqR _ : slots) argEnv =
    slotFieldPis (shiftTy Zero q) slots (shiftArgs Zero argEnv)
slotFieldPis q (SPrimField _ : slots) argEnv =
    slotFieldPis q slots argEnv
slotFieldPis q (SSizeOrd{} : slots) argEnv =
    slotFieldPis q slots argEnv
slotFieldPis q (SField fieldPi _ : slots) argEnv =
    caseFieldMult q (substParamsD Zero argEnv fieldPi)
        : slotFieldPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero argEnv)

-- | The datatype and its arguments of a case binder.
caseTyCon :: Id -> M (TyCon, [R.Type])
caseTyCon b = case splitTyConApp_maybe (idType b) of
    Just r -> pure r
    Nothing -> failM ("case on a non-datatype: " ++ pp (idType b))

{- | Translate an ordinary case expression. The case binder becomes a
@let@, as in "DHCore.Import", and each alternative becomes a function of
the existential types, the equations and the fields of its constructor. A
@DEFAULT@ alternative is expanded to each missing constructor. An
alternative that GHC omits becomes 'EAbsurd' when one of its equations
relates two promoted constructors with different indices; otherwise the
binding is outside the subset. See Note [Omitted alternatives] in
"DHCore.Dep.Typing".
-}

-- | Check raw alternatives against the same worker telescope used at construction.
checkUnpackedWorkerAlts :: TyCon -> [Maybe R.Type] -> [R.Type] -> [Core.CoreAlt] -> M ()
checkUnpackedWorkerAlts tc mask tyArgs alts = do
    let tags = [con | Core.Alt con _ _ <- alts]
    unless (length tags == length (nub tags)) $
        failM ("duplicate constructor alternative for scalar worker type: " ++ pp tc)
    forM_ alts $ \case
        Core.Alt Core.DEFAULT [] _ -> pure ()
        Core.Alt (Core.DataAlt dc) binders _
            | elemIndex dc (tyConDataCons tc) == Just (dataConTag dc - 1) -> do
                layout <- checkedScalarLayout mask dc
                unless (null layout) $ do
                    let prep = TySubst.zipTvSubst (dataConUnivTyVars dc) tyArgs
                        rep = dataConRepArgTys dc
                        valid v field =
                            Var.isNonCoVarId v
                                && idType v `eqType` TySubst.substTy prep (R.scaledThing field)
                    unless (length binders == length rep && and (zipWith valid binders rep)) $
                        failM ("scalar worker alternative disagrees with its representation: " ++ pp dc)
        _ -> failM ("invalid constructor alternative for scalar worker type: " ++ pp tc)

{- Note [Int# result of an indexed constructor case]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A GADT constructor alternative can end in a nominal equality binder.
The kernel represents that binder by a coercion lambda whose result
must have kind KType. Core allows the alternative to return Int#.

Translate this case with result Int. Each selected alternative puts
its Int# in I#. ECon demands a TagPrim field before the constructor
is ready. The outer case demands that I# and immediately returns the
observed field. This adds no demand to unselected alternatives and
preserves the original worker result type and its call sites.
DHCore.Dep.Prim.IntResult proves the strict adapter reduction.
-}

-- See Note [Coercion existentials in worker telescopes].
trCase :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> M Expr
trCase env (Core.Case dict innerWild _ [Core.Alt (Core.DataAlt dc) bs (Core.Coercion rhsCo)]) b resTy [Core.Alt Core.DEFAULT [] rhs]
    | isCoVar b
    , Just (tc, _) <- splitTyConApp_maybe (idType innerWild)
    , not (isNewTyCon tc)
    , tyConDataCons tc == [dc]
    , not (innerWild `elemVarSet` tyCoVarsOfCo rhsCo) =
        let scope = mkInScopeSet (exprsFreeVars [rhs, Core.Coercion rhsCo])
            subst = CoreSubst.extendCvSubst (CoreSubst.extendSubstInScopeList (CoreSubst.mkEmptySubst scope) (b : bs)) b rhsCo
            rhs' = CoreSubst.substExpr subst rhs
         in trCase env dict innerWild resTy [Core.Alt (Core.DataAlt dc) bs rhs']
trCase env scrut b resTy alts = case Core.collectArgs scrut of
    (Core.Var sel, args)
        | Just cls <- isClassOpId_maybe sel
        , isCoVar b
        , [Core.Alt Core.DEFAULT [] rhs] <- alts -> do
            unless (varType b `eqType` exprType scrut) $ failM ("equality selector result disagrees with its case binder: " ++ pp b)
            let tc = classTyCon cls
                (selTvs, bodyTy) = splitForAllVars (idType sel)
                (tyArgs, rest) = splitAt (length selTvs) args
            supportedAlgTyCon tc
            dc <- case tyConDataCons tc of
                [dcon] -> pure dcon
                _ -> failM ("class without a single dictionary constructor: " ++ pp tc)
            valIdx <- case elemIndex (idName sel) (map idName (classAllSelIds cls)) of
                Just idx -> pure idx
                Nothing -> failM ("unknown class selector: " ++ pp sel)
            tsGhc <- forM tyArgs $ \a -> case a of
                Core.Type t -> pure t
                _ -> failM ("expected a type argument to equality selector: " ++ pp sel)
            dict <- case rest of
                [d] -> pure d
                _ -> failM ("equality class selector without dictionary argument: " ++ pp sel)
            (predTy, _) <- case splitFunPred bodyTy of
                Just p -> pure p
                Nothing -> failM ("equality class selector without constraint arrow: " ++ pp sel)
            let subst = TySubst.zipTvSubst selTvs tsGhc
            tcArgs <- case splitTyConApp_maybe (TySubst.substTy subst predTy) of
                Just (tc', as) | tc' == tc -> pure as
                _ -> failM ("equality class selector predicate mismatch: " ++ pp sel)
            let mask = maskOf tc tcArgs
            (_, declSlots) <- tyConInfoMasked tc mask
            slots <- trSlotsMasked declSlots mask dc
            unless (valIdx < length slots) $
                failM ("equality class selector index out of range: " ++ pp sel)
            case slots !! valIdx of
                SEq _ | Just (R.Nominal, _, _) <- getEqPredTys_maybe (varType b) -> pure ()
                SEqR _ | Just (R.Representational, _, _) <- getEqPredTys_maybe (varType b) -> pure ()
                _ -> failM ("non-equality class selector binding a coercion variable: " ++ pp sel)
            dict' <- trExpr env dict
            r <- trTy env resTy
            slotArgs <- mapM (slotArgIn env) declSlots
            ts <- (slotArgs ++) <$> mapM (trTy env) (unmasked mask tcArgs)
            let argEnv = Syn.tyArgs (revTys ts)
                ty = galtTy slots (slotFieldPis TMultMany slots argEnv) argEnv r
            alt <- selBindAlt env dc slots ty valIdx b rhs
            pure (ECase TMultMany dict' r [alt])
    _ -> do
        (tc, tyArgs) <- caseTyCon b
        supportedTyCon tc
        let mask = maskOf tc tyArgs
        when (any (not . null . unpackedLiftedFields mask) (tyConDataCons tc)) $
            checkUnpackedWorkerAlts tc mask tyArgs alts
        (d, declSlots) <- tyConInfoMasked tc mask
        q <- trMultTy env (Var.idMult b)
        scrut' <- trExpr env scrut
        decl <- M (\s -> Right (Map.lookup d (stDecls s), s))
        let caseAlg cons = do
                -- See Note [Int# result of an indexed constructor case].
                let endsInNominalEq (MkCon slots) = case reverse slots of
                        SEq{} : _ -> True
                        _ -> False
                resultBox <-
                    if resTy `eqType` mkTyConApp intPrimTyCon [] && any endsInNominalEq cons
                        then do
                            unless (idType b `eqType` exprType scrut && all (\(Core.Alt _ _ rhs) -> exprType rhs `eqType` resTy) alts) $
                                failM "Int# constructor case has a mismatched binder or result type"
                            (intDecl, _) <- tyConInfoMasked (dataConTyCon intDataCon) []
                            pure (Just (nat intDecl))
                        else pure Nothing
                let boxResult = maybe id boxIntResult resultBox
                    trArm scope rhs = boxResult <$> trExprAt scope resTy rhs
                    resultType scope = maybe (trTy scope resTy) (pure . TCon) resultBox
                    unbox = if isJust resultBox then unboxIntResult else id
                    bDead =
                        not (isCoVar b)
                            && not (any ((b `elemVarSet`) . tyCoVarsOfType) (resTy : tyArgs))
                            && not (any (\(Core.Alt _ bs rhs) -> b `elemVarSet` exprFreeVars (Core.mkLams bs rhs)) alts)
                    hasLinearInEnv =
                        any (\case BVar v -> Var.isNonCoVarId v && not (isManyTy (Var.idMult v)); _ -> False) env
                    isPlainFieldSlot (SField _ _) = True
                    isPlainFieldSlot (SPrimField _) = True
                    isPlainFieldSlot _ = False
                    isManyFieldSlot (SField TMultMany _) = True
                    isManyFieldSlot (SPrimField _) = True
                    isManyFieldSlot _ = False
                    canReconstructCaseBndr =
                        not bDead
                            && q /= TMultMany
                            && not (isCoVar b)
                            && not (any ((b `elemVarSet`) . tyCoVarsOfType) (resTy : tyArgs))
                            && not (any (\(Core.Alt _ bs rhs) -> varUsedInTypes b bs rhs) alts)
                            && not (any (\(Core.Alt con _ rhs) -> con == Core.DEFAULT && b `elemVarSet` exprFreeVars rhs) alts)
                            && all
                                ( \(dc, MkCon slots) -> case findAlt dc alts of
                                    Just (Core.Alt _ bs rhs)
                                        | b `elemVarSet` exprFreeVars (Core.mkLams bs rhs) ->
                                            isVanillaDataCon dc && b `notElem` bs && all isPlainFieldSlot slots
                                    _ -> True
                                )
                                (zip (tyConDataCons tc) cons)
                let liftedRes = isJust resultBox || isLiftedTypeKind (typeKind resTy)
                if bDead || canReconstructCaseBndr
                    then do
                        -- GHC's IfaceToCore.tcIfaceExpr hardcodes case_mult = ManyTy for every
                        -- deserialized IfaceCase (for example linear-base's lseq on ()). When the
                        -- case binder is dead and every constructor has zero slots, scrutinizing at
                        -- TMultOne forces the scrutinee once without extracting any fields.
                        let qEff =
                                if bDead && q == TMultMany && hasLinearInEnv && all (\(MkCon ss) -> null ss) cons
                                    then TMultOne
                                    else q
                        r <- resultType env
                        slotArgs <- mapM (slotArgIn env) declSlots
                        ts <- (slotArgs ++) <$> mapM (trTy env) (unmasked mask tyArgs)
                        let argEnv = Syn.tyArgs (revTys ts)
                        alts' <- forM (zip (tyConDataCons tc) cons) $ \(dc, MkCon slots) -> case findAlt dc alts of
                            Just (Core.Alt _ bs rhs) ->
                                let rhs'
                                        | canReconstructCaseBndr && b `elemVarSet` exprFreeVars (Core.mkLams bs rhs) =
                                            let bLocal =
                                                    if all isManyFieldSlot slots
                                                        then Var.setIdMult b manyDataConTy
                                                        else b
                                                conExpr = Core.mkConApp dc (map Core.Type tyArgs ++ map Core.varToCoreExpr bs)
                                             in Core.Let (Core.NonRec bLocal conExpr) rhs
                                        | otherwise = rhs
                                 in altLams env dc qEff argEnv slots bs trArm rhs' liftedRes
                            Nothing ->
                                let ty = galtTy slots (slotFieldPis qEff slots argEnv) argEnv r
                                 in case [rhs | Core.Alt Core.DEFAULT [] rhs <- alts] of
                                        [rhs] -> defaultAlt env dc slots ty (`trArm` rhs)
                                        _ -> absurdAlt env dc slots ty
                        pure (unbox (ECase qEff scrut' r alts'))
                    else do
                        bTy <- trTy env (idType b)
                        let inner = BVar b : env
                            q1 = shiftTy Zero q
                        r <- resultType inner
                        slotArgs <- mapM (slotArgIn inner) declSlots
                        ts <- (slotArgs ++) <$> mapM (trTy inner) (unmasked mask tyArgs)
                        let argEnv = Syn.tyArgs (revTys ts)
                        alts' <- forM (zip (tyConDataCons tc) cons) $ \(dc, MkCon slots) -> case findAlt dc alts of
                            Just (Core.Alt _ bs rhs) -> altLams inner dc q1 argEnv slots bs trArm rhs liftedRes
                            Nothing ->
                                let ty = galtTy slots (slotFieldPis q1 slots argEnv) argEnv r
                                 in case [rhs | Core.Alt Core.DEFAULT [] rhs <- alts] of
                                        [rhs] -> defaultAlt inner dc slots ty (`trArm` rhs)
                                        _ -> absurdAlt inner dc slots ty
                        pure (ELet q bTy scrut' (unbox (ECase q1 (EVar 0) r alts')))
        case decl of
            Just (MkNewDecl _ _) -> case alts of
                [Core.Alt Core.DEFAULT [] rhs] -> do
                    bTy <- trTy env (idType b)
                    ELet q bTy scrut' <$> trExprAt (BVar b : env) resTy rhs
                _ -> failM ("case on newtype: " ++ pp tc)
            Just (MkDecl _ cons) -> caseAlg cons
            Just (MkCoDecl _ cons) -> caseAlg cons
            Just MkFamilyDecl{} -> failM ("case on a type family: " ++ pp tc)
            Nothing -> failM ("declaration in progress: " ++ pp tc)

-- | Whether any later slot mentions binder @d@.
slotsMention :: Nat -> [Slot] -> Bool
slotsMention _ [] = False
slotsMention d (SEx k : ss) = not (freshFlagK d k) || slotsMention (Succ d) ss
slotsMention d (SEq (MkEqn l r) : ss) = not (freshFlagTy d l) || not (freshFlagTy d r) || slotsMention (Succ d) ss
slotsMention d (SEqR (MkEqn l r) : ss) = not (freshFlagTy d l) || not (freshFlagTy d r) || slotsMention d ss
slotsMention d (SPrimField _ : ss) = slotsMention d ss
slotsMention d (SSizeOrd _ _ l r : ss) = not (freshFlagTy d l) || not (freshFlagTy d r) || slotsMention d ss
slotsMention d (SField mp f : ss) = not (freshFlagTy d mp) || not (freshFlagTy d f) || slotsMention (Succ d) ss

-- | Whether a field binder occurs in any later binder's type or in a type or coercion inside @rhs@.
varUsedInTypes :: Var -> [Var] -> Core.CoreExpr -> Bool
varUsedInTypes x xs rhs = any ((x `elemVarSet`) . tyCoVarsOfType . varType) xs || go rhs
  where
    go (Core.Type t) = x `elemVarSet` tyCoVarsOfType t
    go (Core.Coercion co) = x `elemVarSet` tyCoVarsOfCo co
    go (Core.Lam v e) = x `elemVarSet` tyCoVarsOfType (varType v) || (v /= x && go e)
    go (Core.App f a) = go f || go a
    go (Core.Let (Core.NonRec b r) e) = x `elemVarSet` tyCoVarsOfType (varType b) || go r || (b /= x && go e)
    go (Core.Let (Core.Rec ps) e) =
        any (\(b, _) -> x `elemVarSet` tyCoVarsOfType (varType b)) ps
            || (all ((/= x) . fst) ps && (any (go . snd) ps || go e))
    go (Core.Case sc cb r alts) =
        go sc
            || x `elemVarSet` tyCoVarsOfType (varType cb)
            || x `elemVarSet` tyCoVarsOfType r
            || (cb /= x && any altHas alts)
    go (Core.Cast e co) = go e || x `elemVarSet` tyCoVarsOfCo co
    go (Core.Tick _ e) = go e
    go (Core.Pack schema w e) = x `elemVarSet` tyCoVarsOfType schema || x `elemVarSet` tyCoVarsOfType w || go e
    go (Core.Unpack w p pkg body) =
        x `elemVarSet` tyCoVarsOfType (varType w)
            || x `elemVarSet` tyCoVarsOfType (varType p)
            || go pkg
            || (w /= x && p /= x && go body)
    go Core.Var{} = False
    go Core.Lit{} = False
    altHas (Core.Alt _ bs e) = any ((x `elemVarSet`) . tyCoVarsOfType . varType) bs || (x `notElem` bs && go e)

{- | Lambdas over the binders of an alternative, in telescope order: a
type lambda at an existential slot, a coercion lambda at an equation
slot, and an ordinary or retained lambda at a field slot.
-}
altLams :: [Bnd] -> DataCon -> Ty -> [Arg] -> [Slot] -> [Var] -> ([Bnd] -> Core.CoreExpr -> M Expr) -> Core.CoreExpr -> Bool -> M Expr
altLams env _ _ _ [] [] trArm rhs _ = trArm env rhs
altLams env dc q argEnv (SEx _ : slots) (x : xs) trArm rhs liftedRes
    | isTyVar x =
        ETLam ModeP
            <$> trKind env (tyVarKind x)
            <*> altLams (BVar x : env) dc (shiftTy Zero q) (ArgTy (TVar Zero) : shiftArgs Zero argEnv) slots xs trArm rhs liftedRes
altLams env dc q argEnv (SEq _ : slots) (x : xs) trArm rhs liftedRes
    | isCoVar x
    , Just (R.Nominal, _, _) <- getEqPredTys_maybe (varType x) =
        let Pair t1 t2 = coVarTypes x
         in ECoLam
                <$> trTy env t1
                <*> trTy env t2
                <*> altLams (BVar x : env) dc (shiftTy Zero q) (ArgCo (CoVar Zero) : shiftArgs Zero argEnv) slots xs trArm rhs liftedRes
altLams env dc q argEnv (SEqR _ : slots) (x : xs) trArm rhs liftedRes
    | isCoVar x
    , Just (R.Representational, l, r) <- getEqPredTys_maybe (varType x) =
        ECoLamR
            <$> trLiftedTy env l
            <*> trLiftedTy env r
            <*> altLams (BVar x : env) dc (shiftTy Zero q) (shiftArgs Zero argEnv) slots xs trArm rhs liftedRes
altLams env dc q argEnv (SPrimField p : slots) (x : xs) trArm rhs liftedRes
    | not (isTyVar x || isCoVar x) = do
        t <- trTy env (varType x)
        unless (t == TPrim p) $ failM ("wrong primitive field binder: " ++ pp x)
        ELam ModeP TMultMany (TArr ModeP unmatchableTy TMultMany TMatchability (TPrim p))
            <$> altLams (BPrimVar x : env) dc (shiftTy Zero q) (shiftArgs Zero argEnv) slots xs trArm rhs liftedRes
altLams env dc q argEnv (SSizeOrd{} : slots) (x : xs) trArm rhs liftedRes
    | not (isTyVar x || isCoVar x)
    , Size.isSizeOrdPredTy (varType x) =
        ESizeOrdLam
            <$> trTy env (varType x)
            <*> altLams (BVar x : env) dc (shiftTy Zero q) (shiftArgs Zero argEnv) slots xs trArm rhs liftedRes
altLams env dc q argEnv (SField fieldPi _ : slots) (x : xs) trArm rhs liftedRes
    | not (isTyVar x || isCoVar x) =
        let mp = caseFieldMult q (substParamsD Zero argEnv fieldPi)
            useRet = slotsMention Zero slots || ((not (null slots) || liftedRes) && varUsedInTypes x xs rhs)
            mkLam = if useRet then ELamR ModeP Required mp else ELam ModeP mp
         in mkLam
                <$> trTy env (varType x)
                <*> altLams (BVar x : env) dc (shiftTy Zero q) (ArgTy (TVar Zero) : shiftArgs Zero argEnv) slots xs trArm rhs liftedRes
altLams _ dc _ _ _ _ _ _ _ = failM ("alternative binders do not match their constructor: " ++ pp dc)

{- | The expansion of a @DEFAULT@ alternative: binders that follow the
slots of the constructor and the type @ty@ of the alternative
('galtTy'). A non-dependent 'SField' slot shifts @b@ under 'ELam', because
'TArr' does not bind a variable in 'Ty'.
-}
defaultAlt :: [Bnd] -> DataCon -> [Slot] -> Ty -> ([Bnd] -> M Expr) -> M Expr
defaultAlt = defaultAltWith (repeat BAnon)

-- | 'defaultAlt' with the given environment entry for each slot.
defaultAltWith :: [Bnd] -> [Bnd] -> DataCon -> [Slot] -> Ty -> ([Bnd] -> M Expr) -> M Expr
defaultAltWith _ env _ [] _ k = k env
defaultAltWith (x : xs) env dc (SEx _ : slots) (TAll ModeP (TTm (EMatch Unmatchable)) kd b) k = ETLam ModeP kd <$> defaultAltWith xs (x : env) dc slots b k
defaultAltWith (x : xs) env dc (SEq _ : slots) (TCoArr t1 t2 b) k = ECoLam t1 t2 <$> defaultAltWith xs (x : env) dc slots b k
defaultAltWith (x : xs) env dc (SEqR _ : slots) (TCoArrR t1 t2 b) k = ECoLamR t1 t2 <$> defaultAltWith xs (x : env) dc slots b k
defaultAltWith (x : xs) env dc (SField _ _ : slots) (TArr ModeP (TTm (EMatch Unmatchable)) mp a b) k = ELam ModeP mp a <$> defaultAltWith xs (x : env) dc slots (shiftTy 0 b) k
defaultAltWith (x : xs) env dc (SField _ _ : slots) (TPi ModeP Required mp a b) k = ELamR ModeP Required mp a <$> defaultAltWith xs (x : env) dc slots b k
defaultAltWith (x : xs) env dc (SPrimField _ : slots) (TArr ModeP (TTm (EMatch Unmatchable)) mp a b) k = ELam ModeP mp a <$> defaultAltWith xs (x : env) dc slots (shiftTy 0 b) k
defaultAltWith (x : xs) env dc (SSizeOrd{} : slots) (TSizeArr p b) k = ESizeOrdLam p <$> defaultAltWith xs (x : env) dc slots (shiftTy 0 b) k
defaultAltWith _ _ dc _ _ _ = failM ("importer bug: an alternative type does not match its constructor: " ++ pp dc)

{- | An omitted alternative: binders along the telescope, up to the first
point where the equations in scope (both outer coercion variables from
@env@ and the constructor's own 'SEq' slots) entail a coercion between two
promoted constructors with different indices, then 'EAbsurd' at that
coercion. A non-dependent 'SField' slot shifts @b@ under 'ELam', because
'TArr' does not bind a variable in 'Ty'.
-}
absurdAlt :: [Bnd] -> DataCon -> [Slot] -> Ty -> M Expr
absurdAlt env0 dc slots ty = do
    eqs0 <- envEqs env0
    sig <- currentSig
    go sig env0 eqs0 slots ty
  where
    shiftEqs = map (\(a, b, c) -> (shiftTy 0 a, shiftTy 0 b, shiftCo 0 c))
    go sig curEnv eqs (SEx _ : ss) (TAll ModeP (TTm (EMatch Unmatchable)) kd b) = ETLam ModeP kd <$> go sig (BAnon : curEnv) (shiftEqs eqs) ss b
    go sig curEnv eqs (SEqR _ : ss) (TCoArrR t1 t2 b) = ECoLamR t1 t2 <$> go sig (BAnon : curEnv) (shiftEqs eqs) ss b
    go sig curEnv eqs (SEq _ : ss) (TCoArr t1 t2 b) =
        let eqs' = (shiftTy 0 t1, shiftTy 0 t2, CoVar (nat 0)) : shiftEqs eqs
            env' = BAnon : curEnv
         in case findApartCo eqs' <|> findApartCallCo sig env' eqs' of
                Just co -> pure (ECoLam t1 t2 (EAbsurd b co))
                Nothing -> ECoLam t1 t2 <$> go sig env' eqs' ss b
    go sig curEnv eqs (SField _ _ : ss) (TArr ModeP (TTm (EMatch Unmatchable)) mp a b) = ELam ModeP mp a <$> go sig (BAnon : curEnv) (shiftEqs eqs) ss (shiftTy 0 b)
    go sig curEnv eqs (SField _ _ : ss) (TPi ModeP Required mp a b) = ELamR ModeP Required mp a <$> go sig (BAnon : curEnv) (shiftEqs eqs) ss b
    go sig curEnv eqs (SPrimField _ : ss) (TArr ModeP (TTm (EMatch Unmatchable)) mp a b) = ELam ModeP mp a <$> go sig (BAnon : curEnv) (shiftEqs eqs) ss (shiftTy 0 b)
    go sig curEnv eqs (SSizeOrd{} : ss) (TSizeArr p b) = ESizeOrdLam p <$> go sig (BAnon : curEnv) (shiftEqs eqs) ss (shiftTy 0 b)
    go sig curEnv eqs [] r = case findApartCo eqs <|> findApartCallCo sig curEnv eqs of
        Just co -> pure (EAbsurd r co)
        Nothing -> failM ("omitted alternative without a contradictory equation: " ++ pp dc)
    go _ _ _ _ _ = failM "importer bug: an alternative type does not match its constructor"

-- | Collect nominal equality coercions bound in @env@.
envEqs :: [Bnd] -> M [(Ty, Ty, Co)]
envEqs env = go 0 env
  where
    go _ [] = pure []
    go i (BRefinement l r : rest) = do
        more <- go (i + 1) rest
        let liftSide t = iterate (shiftTy Zero) t !! (i + 1)
        pure ((liftSide l, liftSide r, CoVar (nat i)) : more)
    go i (BVar v : rest)
        | isCoVar v
        , Just (l, r) <- eqSides (varType v) = do
            res <- tryM ((,) <$> trTy env l <*> trTy env r)
            more <- go (i + 1) rest
            pure $ case res of
                Right (t1, t2) -> (t1, t2, CoVar (nat i)) : more
                Left _ -> more
    go i (_ : rest) = go (i + 1) rest

-- | Both applications must support nominal inverse projection.
rigidHeads :: Ty -> Ty -> Bool
rigidHeads f g = isJust (rigidHead f) && isJust (rigidHead g)

-- | Use the kernel's apartness test when constructing an omitted alternative.
outerHeadTag :: Ty -> Maybe Nat
outerHeadTag t = case tyHeadOf t of
    Just (TyHeadOf n _) -> Just n
    Nothing -> Nothing

-- | Whether a type has a rigid outer head constructor.
hasOuterHead :: Ty -> Bool
hasOuterHead (TTm (ELit _)) = True
hasOuterHead (TTm (EMatch _)) = True
hasOuterHead t = case outerHeadTag t of
    Just _ -> True
    Nothing -> False

{- | Derive a coercion witnessing 'Apart' between two types with distinct
outer heads from a list of nominal equalities in scope, via symmetric and
transitive closure plus 'CoNth', 'CoAppL', 'CoAppR', 'CoDom', and 'CoCod'
decomposition.
-}
findApartCo :: [(Ty, Ty, Co)] -> Maybe Co
findApartCo eqs0 = search (2 :: Int) (expandEdges eqs0)
  where
    expandEdges eqs =
        let base = concatMap (\(a, b, c) -> [(a, b, c), (b, a, CoSym c)]) eqs
            decomposed = concatMap decomp base
         in base ++ decomposed
    decomp (TPro d1 i1 _ fs, TPro d2 i2 _ gs, c)
        | d1 == d2 && i1 == i2 && length fs == length gs =
            [(f, g, CoNth (nat k) c) | (k, (f, g)) <- zip [0 :: Int ..] (zip fs gs)]
    decomp (t1@(TApp f1 a1), t2@(TApp f2 a2), c) = case (tConSpine t1, tConSpine t2) of
        (IsConSpine d1 ts, IsConSpine d2 us)
            | d1 == d2 && length ts == length us ->
                [(t, u, CoNth (nat k) c) | (k, (t, u)) <- zip [0 :: Int ..] (zip ts us)]
        _ | rigidHeads f1 f2 -> [(f1, f2, CoAppL c), (a1, a2, CoAppR c)]
        _ -> []
    decomp (TArr _ _ mp1 a1 b1, TArr _ _ mp2 a2 b2, c) =
        [(mp1, mp2, CoSelMult c), (a1, a2, CoDom c), (b1, b2, CoCod c)]
    decomp _ = []
    direct edges = case [f c | (a, b, c) <- edges, Just f <- [apartCo a b]] of
        co : _ -> Just co
        [] -> Nothing
    search rounds edges
        | Just co <- direct edges = Just co
        | otherwise =
            let starts = [a | (a, _, _) <- edges, hasOuterHead a]
                reached = concatMap (bfs edges) starts
             in case [f c | (a, b, c) <- reached, Just f <- [apartCo a b]] of
                    co : _ -> Just co
                    [] | rounds <= 0 -> Nothing
                    [] ->
                        let extra = concatMap decomp reached
                         in if null extra then Nothing else search (rounds - 1) (edges ++ extra)
    bfs edges start = goBfs (5 :: Int) [start] [(start, CoRefl start)] []
      where
        goBfs 0 _ _ acc = acc
        goBfs _ _ [] acc = acc
        goBfs depth visited frontier acc =
            let next =
                    [ (b, if a == start then c else CoTrans co c)
                    | (a, co) <- frontier
                    , (a', b, c) <- edges
                    , a' == a
                    , b `notElem` visited
                    ]
                uniq [] seen = []
                uniq ((b, co) : rs) seen
                    | b `elem` seen = uniq rs seen
                    | otherwise = (b, co) : uniq rs (b : seen)
                next' = uniq next visited
                acc' = [(start, b, co) | (b, co) <- next', hasOuterHead b, b /= start] ++ acc
             in goBfs (depth - 1) (map fst next' ++ visited) next' acc'

{- | Propagate variable equalities into call arguments ('CoCall') and reduce
transparent or step-reducible calls to expose apart outer heads when
'findApartCo' alone does not find a contradiction.
-}
findApartCallCo :: Sig -> [Bnd] -> [(Ty, Ty, Co)] -> Maybe Co
findApartCallCo sig curEnv eqs0
    | null derived = Nothing
    | otherwise = findApartCo (eqs0 ++ derived)
  where
    base = concatMap (\(a, b, c) -> [(a, b, c), (b, a, CoSym c)]) eqs0
    decomp (TPro d1 i1 _ fs, TPro d2 i2 _ gs, c)
        | d1 == d2 && i1 == i2 && length fs == length gs =
            [(f, g, CoNth (nat k) c) | (k, (f, g)) <- zip [0 :: Int ..] (zip fs gs)]
    decomp (t1@(TApp f1 a1), t2@(TApp f2 a2), c) = case (tConSpine t1, tConSpine t2) of
        (IsConSpine d1 ts, IsConSpine d2 us)
            | d1 == d2 && length ts == length us ->
                [(t, u, CoNth (nat k) c) | (k, (t, u)) <- zip [0 :: Int ..] (zip ts us)]
        _ | rigidHeads f1 f2 -> [(f1, f2, CoAppL c), (a1, a2, CoAppR c)]
        _ -> []
    decomp (TArr _ _ mp1 a1 b1, TArr _ _ mp2 a2 b2, c) =
        [(mp1, mp2, CoSelMult c), (a1, a2, CoDom c), (b1, b2, CoCod c)]
    decomp _ = []
    edges0 = base ++ concatMap decomp base
    isTVar TVar{} = True
    isTVar _ = False
    canUnreflect t = reflect (unreflect t) == t
    varStarts = nub [a | (a, _, _) <- edges0, isTVar a]
    varEqs = concatMap (bfsVar edges0) varStarts
    bfsVar edges start = goBfs (3 :: Int) [start] [(start, CoRefl start)] []
      where
        goBfs 0 _ _ acc = acc
        goBfs _ _ [] acc = acc
        goBfs depth visited frontier acc =
            let next =
                    [ (b, if a == start then c else CoTrans co c)
                    | (a, co) <- frontier
                    , (a', b, c) <- edges
                    , a' == a
                    , b `notElem` visited
                    ]
                uniq [] _ = []
                uniq ((b, co) : rs) seen
                    | b `elem` seen = uniq rs seen
                    | otherwise = (b, co) : uniq rs (b : seen)
                next' = uniq next visited
                acc' =
                    [ (start, b, co)
                    | (b, co) <- next'
                    , b /= start
                    , hasOuterHead b || isTVar b
                    , canUnreflect b
                    ]
                        ++ acc
             in goBfs (depth - 1) (map fst next' ++ visited) next' acc'
    derived =
        take
            32
            [ edge
            | (other, TTm callE, cEq) <- edges0
            , (h, args@(_ : _)) <- [splitCallArgs callE]
            , all (\a -> unreflect (reflect a) == a) args
            , (k, ak) <- zip [0 :: Int ..] args
            , let tk = reflect ak
            , isTVar tk
            , (lhsV, rhsV, cV) <- varEqs
            , lhsV == tk
            , let argCos = [if j == k then cV else CoRefl (reflect aj) | (j, aj) <- zip [0 :: Int ..] args]
                  newArgs = [if j == k then unreflect rhsV else aj | (j, aj) <- zip [0 :: Int ..] args]
                  newExpr = foldl EApp h newArgs
                  c1 = CoTrans cEq (CoCall h argCos)
                  directEdge = (other, reflect newExpr, c1)
                  redEdges = case unfoldTransparentHead sig curEnv newExpr of
                    Just (cUnf, unfE) ->
                        let (mcStep, nfTy) = case whnfCoAbstracting sig 12 unfE of
                                Just (cStep, t) -> (Just cStep, t)
                                Nothing -> (Nothing, reflect unfE)
                            cRed = maybe (CoTrans c1 cUnf) (CoTrans (CoTrans c1 cUnf)) mcStep
                         in [(other, nfTy, cRed)]
                    Nothing -> case whnfCoAbstracting sig 12 newExpr of
                        Just (cStep, nfTy) -> [(other, nfTy, CoTrans c1 cStep)]
                        Nothing -> []
            , edge <- directEdge : redEdges
            ]

-- | Check whether an expression exceeds @limit@ AST nodes without traversing further.
exprSizeGt :: Int -> Expr -> Bool
exprSizeGt limit e0 = go [e0] (limit + 1)
  where
    go _ 0 = True
    go [] _ = False
    go (e : rest) n = case e of
        EApp f x -> go (f : x : rest) (n - 1)
        ELam _ _ _ b -> go (b : rest) (n - 1)
        ELamR _ _ _ _ b -> go (b : rest) (n - 1)
        ETLam _ _ b -> go (b : rest) (n - 1)
        ETApp f _ -> go (f : rest) (n - 1)
        ECoLam _ _ b -> go (b : rest) (n - 1)
        ECoLamR _ _ b -> go (b : rest) (n - 1)
        ECoApp f _ -> go (f : rest) (n - 1)
        ECoAppR f _ -> go (f : rest) (n - 1)
        ECast x _ -> go (x : rest) (n - 1)
        ECastR x _ -> go (x : rest) (n - 1)
        ESubMult x _ -> go (x : rest) (n - 1)
        EMultMul x y -> go (x : y : rest) (n - 1)
        ECon _ _ _ _ _ _ es -> go (es ++ rest) (n - 1)
        ECase _ s _ alts -> go (s : alts ++ rest) (n - 1)
        ECaseR _ _ s _ _ alts -> go (s : alts ++ rest) (n - 1)
        ELet _ _ x b -> go (x : b : rest) (n - 1)
        EFix _ b -> go (b : rest) (n - 1)
        _ -> go rest (n - 1)

{- | Abstract a large leading value argument to a lambda head with 'CoAll'+'CoInst'
before weak-head reduction so 'CoStep' chains do not duplicate closed recursive groups.
-}
whnfCoAbstracting :: Sig -> Int -> Expr -> Maybe (Co, Ty)
whnfCoAbstracting sig fuel e = case splitCallArgs e of
    (h@(ELamR _ _ _ domTy _), a0 : rest)
        | exprSizeGt 40 a0
        , reflect a0 == TTm a0 ->
            tryAbstract h domTy a0 rest
    (h@(ELam _ _ domTy _), a0 : rest)
        | exprSizeGt 40 a0
        , reflect a0 == TTm a0 ->
            tryAbstract h domTy a0 rest
    _ -> fallback
  where
    fallback = case whnfCo sig fuel e of
        (Just cStep, nf) -> Just (cStep, reflect nf)
        (Nothing, _) -> Nothing
    tryAbstract h domTy a0 rest =
        let symE = foldl EApp (shiftEN 1 h) (EVar Zero : map (shiftEN 1) rest)
         in case whnfCo sig fuel symE of
                (Just cSym, nfSym)
                    | hasOuterHead (reflect nfSym) ->
                        let c = CoInst (CoAll ModeP unmatchableTy (KTy domTy) cSym) (CoRefl (TTm a0))
                            nfTy = substTy Zero (typeRepl (TTm a0)) (reflect nfSym)
                         in Just (c, nfTy)
                _ -> fallback

{- | A decomposition of a coercion between two types to a coercion between
types with distinct outer heads ('Apart'), if there is one.
-}
apartCo :: Ty -> Ty -> Maybe (Co -> Co)
apartCo a@(TTm (ELit _)) b@(TTm (ELit _)) = id <$ apartDec a b
apartCo a@(TTm (EMatch _)) b@(TTm (EMatch _)) = id <$ apartDec a b
apartCo (TPro d1 i _ fs) (TPro d2 j _ gs)
    | d1 /= d2 || i /= j = Just id
    | otherwise = case [f . CoNth (nat k) | (k, (f1, f2)) <- zip [0 :: Int ..] (zip fs gs), Just f <- [apartCo f1 f2]] of
        f : _ -> Just f
        [] -> Nothing
apartCo (TCon d1) (TCon d2)
    | d1 /= d2 = Just id
    | otherwise = Nothing
apartCo (TApp f1 a1) (TApp f2 a2)
    | rigidHeads f1 f2 = case apartCo f1 f2 of
        Just g -> Just (g . CoAppL)
        Nothing -> (. CoAppR) <$> apartCo a1 a2
    | otherwise = Nothing
apartCo t1@(TArr _ _ mp1 a1 b1) t2@(TArr _ _ mp2 a2 b2)
    | Just _ <- apartDec t1 t2 = Just id
    | otherwise = case apartCo mp1 mp2 of
        Just f -> Just (f . CoSelMult)
        Nothing -> case apartCo a1 a2 of
            Just f -> Just (f . CoDom)
            Nothing -> (. CoCod) <$> apartCo b1 b2
apartCo t1 t2
    | Just h1 <- outerHeadTag t1
    , Just h2 <- outerHeadTag t2
    , h1 /= h2 =
        Just id
apartCo _ _ = Nothing

-- | The alternative of a constructor.
findAlt :: DataCon -> [Core.CoreAlt] -> Maybe Core.CoreAlt
findAlt dc = find is
  where
    is (Core.Alt (Core.DataAlt dc') _ _) = dc == dc'
    is _ = False

{- | Translate a retained match. Each alternative is a retained function of
its fields and then a function of the coercion @scrut ~# C fields@. See
Note [Retained matches] in "DHCore.Dep.Typing". A @DEFAULT@ alternative is
expanded to each missing constructor, with the coercion that GHC does not
bind.
-}
trCaseR :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> M Expr
trCaseR env scrut b resTy alts = do
    (tc, tyArgs) <- caseTyCon b
    supportedAlgTyCon tc
    let mask = maskOf tc tyArgs
    mapM_ (requireSourceFields mask) (tyConDataCons tc)
    (d, declSlots) <- tyConInfoMasked tc mask
    when (b `elemVarSet` exprsFreeVars [rhs | Core.Alt _ _ rhs <- alts]) $
        failM ("used case binder of a retained match: " ++ pp b)
    forM_ (tyConDataCons tc) $ \dc ->
        unless (isVanillaDataCon dc && not (retainedTele dc)) $
            failM ("retained match on non-vanilla constructor: " ++ pp dc)
    q <- trMultTy env (Var.idMult b)
    decl <- M (\s -> Right (Map.lookup d (stDecls s), s))
    cons <- case decl of
        Just (MkDecl _ cs) -> pure cs
        Just (MkCoDecl _ cs) -> pure cs
        _ -> failM ("retained match without datatype declaration: " ++ pp tc)
    scrut' <- trExpr env scrut
    result <- trTy env resTy
    -- The retained branch binders require a lifted result. Delay only the
    -- selected arm and apply its thunk immediately after the match.
    let (r, delayResult, finishCase) = case result of
            TSolo field -> (soloResultThunkTy field, delaySoloResult, forceSoloResult)
            _ -> (result, id, id)
    slotArgs <- mapM (slotArgIn env) declSlots
    ts <- (slotArgs ++) <$> mapM (trTy env) (unmasked mask tyArgs)
    eqs0 <- envEqs env
    let scrutRef = reflect scrut'
        dcs = tyConDataCons tc
        knownTag =
            listToMaybe
                [ natToInt tag
                | (a, b', _) <- eqs0
                , (l, p) <- [(a, b'), (b', a)]
                , l == scrutRef
                , TPro d' tag _ _ <- [p]
                , d' == nat d
                , natToInt tag < length dcs
                ]
        defaultRhss = [rhs | Core.Alt Core.DEFAULT [] rhs <- alts]
    sig <- currentSig
    case (knownTag, defaultRhss) of
        (Just tagIdx, [rhs]) | isNothing (findAlt (dcs !! tagIdx) alts) -> trExprAt env resTy rhs
        _ -> do
            let shiftEqsN n =
                    map
                        ( \(a, b', c) ->
                            (iterate (shiftTy 0) a !! n, iterate (shiftTy 0) b' !! n, iterate (shiftCo 0) c !! n)
                        )
                apartInScope k lhs proTy
                    | null eqs0 = Nothing
                    | otherwise = findApartCo ((shiftTy 0 lhs, shiftTy 0 proTy, CoVar (nat 0)) : shiftEqsN (k + 1) eqs0)
                argEnv = Syn.tyArgs (revTys ts)
            alts' <- forM (zip dcs cons) $ \(dc, MkCon slots) ->
                let pis = slotFieldPis q slots argEnv
                 in case findAlt dc alts of
                        Just (Core.Alt _ bs rhs) -> case reverse bs of
                            co : rfields | isCoVar co -> retainedLams env pis (reverse rfields) $ \env' -> do
                                let Pair t1 t2 = coVarTypes co
                                    k = length rfields
                                t1' <- trTy env' t1
                                t2' <- trTy env' t2
                                case apartInScope k t1' t2' of
                                    Just apartCo ->
                                        let rShifted = iterate (shiftTy 0) r !! (k + 1)
                                         in pure (ECoLam t1' t2' (EAbsurd rShifted apartCo))
                                    Nothing -> ECoLam t1' t2' . delayResult <$> trExprAt (BVar co : env') resTy rhs
                            _
                                | length bs == length (dataConOrigArgTys dc)
                                , not (any (\v -> isTyVar v || isCoVar v) bs) ->
                                    retainedLams env pis bs $ \env' -> do
                                        let k = length bs
                                            fields = [TVar (nat i) | i <- reverse [0 .. k - 1]]
                                            lhs = iterate (shiftTy 0) scrutRef !! k
                                            tsShifted = map (\t -> iterate (shiftTy 0) t !! k) ts
                                            target = TPro (nat d) (nat (dataConTag dc - 1)) tsShifted fields
                                        case apartInScope k lhs target of
                                            Just apartCo ->
                                                let rShifted = iterate (shiftTy 0) r !! (k + 1)
                                                 in pure (ECoLam lhs target (EAbsurd rShifted apartCo))
                                            Nothing -> ECoLam lhs target . delayResult <$> trExprAt (BRefinement lhs target : env') resTy rhs
                            _ -> failM ("alternative of a retained match without a coercion: " ++ pp dc)
                        Nothing -> do
                            let valSubst = TySubst.zipTvSubst (dataConUnivTyVars dc) tyArgs
                                fieldTys = map (TySubst.substTy valSubst . R.scaledThing) (dataConOrigArgTys dc)
                                k = length fieldTys
                            fs <- zipWithM (\m ft -> trTy (replicate m BAnon ++ env) ft) [0 ..] fieldTys
                            let anon = replicate k BAnon
                                fields = [TVar (nat i) | i <- reverse [0 .. k - 1]]
                                lhs = iterate (shiftTy 0) scrutRef !! k
                                tsShifted = map (\t -> iterate (shiftTy 0) t !! k) ts
                                proTy = TPro (nat d) (nat (dataConTag dc - 1)) tsShifted fields
                                rShifted = iterate (shiftTy 0) r !! (k + 1)
                                wrapFields body = foldr (\(mp, f) acc -> ELamR ModeP Required mp f acc) body (zip pis fs)
                            case apartInScope k lhs proTy of
                                Just apartCo -> pure (wrapFields (ECoLam lhs proTy (EAbsurd rShifted apartCo)))
                                Nothing -> case defaultRhss of
                                    [rhs] -> do
                                        body <- trExprAt (BRefinement lhs proTy : anon ++ env) resTy rhs
                                        pure (wrapFields (ECoLam lhs proTy (delayResult body)))
                                    _ -> do
                                        let eqs' = (shiftTy 0 lhs, shiftTy 0 proTy, CoVar (nat 0)) : shiftEqsN (k + 1) eqs0
                                        case findApartCo eqs' <|> findApartCallCo sig (BRefinement lhs proTy : anon ++ env) eqs' of
                                            Just co -> pure (wrapFields (ECoLam lhs proTy (EAbsurd rShifted co)))
                                            Nothing -> failM ("no alternative for " ++ pp dc)
            pure (finishCase (ECaseR q scrutRef scrut' (CoRefl scrutRef) r alts'))

-- | Retained lambdas over the fields of an alternative of a retained match.
retainedLams :: [Bnd] -> [Ty] -> [Var] -> ([Bnd] -> M Expr) -> M Expr
retainedLams env _ [] k = k env
retainedLams env (mp : mps) (x : xs) k = ELamR ModeP Required mp <$> trTy env (varType x) <*> retainedLams (BVar x : env) mps xs k
retainedLams env [] (x : xs) k = ELamR ModeP Required TMultMany <$> trTy env (varType x) <*> retainedLams (BVar x : env) [] xs k

{- Note [Native index alias alternatives]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
When GHC ANF-binds a computed index scrutinee @e@ to a case binder @b@, it
emits a @DEFAULT [cv]@ alias alternative (@isNativeIndexAliasAlt@ in
@GHC.Core.Lint@). The fresh local nominal coercion @cv@ has type
@TermVarTy b ~# idx@, where @idx@ is the canonical type index of @e@.

The kernel encodes this form without new syntax:

  ECoApp (EApp (ELamR Required bTy (ECoLam (TVar Zero) (shiftTy Zero idx') body')) scrut') coProof

Because @TCoArr (TVar Zero) (shiftTy Zero idx') ...@ mentions @TVar Zero@,
'mkRetFun' always produces a dependent 'TPi' type. Applying @scrut'@ substitutes
@reflect scrut'@ for @TVar Zero@, turning the coercion arrow into
@reflect scrut' ~ idx'@. Applying @coProof@ (reflexivity or 'bridgeCastTy')
supplies the nominal witness and yields the case result type.

Every Core Lint invariant is checked before translation: @cv@ is a local nominal
'CoVar', @b@ matches the scrutinee type, neither @b@ nor @cv@ escapes @resTy@,
the left endpoint of @cv@ is @TermVarTy b@, the right endpoint does not mention
@b@, and @reflect scrut'@ bridges to @idx'@. Any mismatch fails closed.
-}

{- Note [Dead proof binders on non-vanilla alternatives]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
When GHC matches on an indexed GADT or strict retained record constructor, it
can append a trailing nominal proof 'CoVar' (@isNativeIndexedDataAlt@ or
@isStrictRetainedRecordDataAlt@ in @GHC.Core.Lint@) even when the alternative
body does not use that proof.

The kernel's 'ECaseR' currently covers vanilla constructors only. When the
trailing nominal proof 'CoVar' on a non-vanilla constructor does not occur free
in the alternative body ('exprFreeVars'), dropping it yields an ordinary GADT
alternative checked by 'trCase' and 'ECase'. When the proof is live, it stays
attached and 'trCaseR' fails closed cleanly.
-}

{- | Translate a case with a @DEFAULT [cv]@ native index alias alternative.
See Note [Native index alias alternatives].
-}
trCaseAlias :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> M Expr
trCaseAlias env scrut b resTy alts = case partition isDefaultAlt alts of
    ([Core.Alt Core.DEFAULT [cv] defRhs], rest)
        | isCoVar cv && isLocalId cv && not (isCoVar b) -> do
            unless (exprType scrut `eqTypeIgnoringMultiplicity` idType b) $
                failM ("native index alias binder disagrees with scrutinee: " ++ pp b)
            when (b `elemVarSet` tyCoVarsOfType resTy || cv `elemVarSet` tyCoVarsOfType resTy) $
                failM ("native index alias binder escapes result type: " ++ pp b)
            (lhsGhc, rhsGhc) <- case eqSides (varType cv) of
                Just sides -> pure sides
                Nothing -> failM ("non-nominal native index alias proof: " ++ pp cv)
            case coreFullView lhsGhc of
                R.TermVarTy b' | b' == b -> pure ()
                _ -> failM ("native index alias proof left side must name the case binder: " ++ pp cv)
            when (b `elemVarSet` tyCoVarsOfType rhsGhc) $
                failM ("native index alias proof right side mentions the case binder: " ++ pp cv)
            bTy <- trLiftedTy env (idType b)
            scrut' <- trExpr env scrut
            idx' <- trTy env rhsGhc
            let scrutRef = reflect scrut'
            coProof <-
                if scrutRef == idx'
                    then pure (CoRefl scrutRef)
                    else case bridgeCastTy scrutRef idx' of
                        Just br -> pure br
                        Nothing -> failM ("native index alias proof disagrees with scrutinee index: " ++ pp cv)
            q <- trMultTy env (Var.idMult b)
            let innerEnv = BVar cv : BVar b : env
            body' <- case rest of
                [] -> trExpr innerEnv defRhs
                _ -> trExpr innerEnv (Core.Case (Core.Var b) b resTy (Core.Alt Core.DEFAULT [] defRhs : rest))
            pure (ECoApp (EApp (ELamR ModeP Required q bTy (ECoLam (TVar Zero) (shiftTy Zero idx') body')) scrut') coProof)
    _ -> failM ("invalid DEFAULT alternative binders: " ++ pp b)
  where
    isDefaultAlt (Core.Alt Core.DEFAULT _ _) = True
    isDefaultAlt _ = False

{- | One translated top-level binding: its name, its kernel type (from the
GHC type of the binder), and its kernel expression. Each part is either a
reason why it is outside the subset, or the translation. A transparent
binding takes two context entries. See Note [Transparent source-table rows].
-}
data Binding = Binding
    { bindingName :: String
    , bindingType :: Either String Ty
    , bindingExpr :: Either String Expr
    , bindingTransparent :: Bool
    }

-- | The result of the importer: the signature and the bindings in order.
data Imported = Imported
    { importedSig :: Sig
    , importedBindings :: [Binding]
    }

-- | Completed signature, canonical declaration keys, and on-demand named bindings.
data CheckImportResult = CheckImportResult
    { cirSig :: !Sig
    , cirDeclKeys :: !(IntMap.IntMap DeclKey)
    , cirFamilyNormalizations :: Set.Set String
    , cirBindings :: ![Either String (GlobalKey, Binding)]
    }

-- | Collect all type constructors occurring in a Core expression's types and coercions.
exprTyCons :: Core.CoreExpr -> [TyCon]
exprTyCons = go
  where
    go (Core.Var v) = nonDetEltsUniqSet (tyConsOfType (idType v))
    go (Core.Lit _) = []
    go (Core.App f a) = go f ++ go a
    go (Core.Lam b e) = nonDetEltsUniqSet (tyConsOfType (varType b)) ++ go e
    go (Core.Let (Core.NonRec b rhs) body) =
        nonDetEltsUniqSet (tyConsOfType (varType b)) ++ go rhs ++ go body
    go (Core.Let (Core.Rec ps) body) =
        concatMap (\(b, r) -> nonDetEltsUniqSet (tyConsOfType (varType b)) ++ go r) ps ++ go body
    go (Core.Case s b r alts) =
        go s
            ++ nonDetEltsUniqSet (tyConsOfType (varType b))
            ++ nonDetEltsUniqSet (tyConsOfType r)
            ++ concatMap (\(Core.Alt _ bs rhs) -> concatMap (nonDetEltsUniqSet . tyConsOfType . varType) bs ++ go rhs) alts
    go (Core.Cast e co) =
        let Pair l r = coercionKind co
         in go e ++ nonDetEltsUniqSet (tyConsOfType l) ++ nonDetEltsUniqSet (tyConsOfType r)
    go (Core.Tick _ e) = go e
    go (Core.Type t) = nonDetEltsUniqSet (tyConsOfType t)
    go (Core.Coercion co) =
        let Pair l r = coercionKind co
         in nonDetEltsUniqSet (tyConsOfType l) ++ nonDetEltsUniqSet (tyConsOfType r)
    go (Core.Pack exTy witTy e) =
        nonDetEltsUniqSet (tyConsOfType exTy) ++ nonDetEltsUniqSet (tyConsOfType witTy) ++ go e
    go (Core.Unpack tv b scrut body) =
        nonDetEltsUniqSet (tyConsOfType (varType tv))
            ++ nonDetEltsUniqSet (tyConsOfType (varType b))
            ++ go scrut
            ++ go body

-- | Collect all variable names (both local and global top-level 'Id's) occurring in a Core expression.
exprAllVarNames :: Core.CoreExpr -> [Name]
exprAllVarNames = go
  where
    go (Core.Var v) = [idName v]
    go (Core.Lit _) = []
    go (Core.App f a) = go f ++ go a
    go (Core.Lam _ e) = go e
    go (Core.Let (Core.NonRec _ rhs) body) = go rhs ++ go body
    go (Core.Let (Core.Rec ps) body) = concatMap (go . snd) ps ++ go body
    go (Core.Case s _ _ alts) = go s ++ concatMap (\(Core.Alt _ _ rhs) -> go rhs) alts
    go (Core.Cast e _) = go e
    go (Core.Tick _ e) = go e
    go (Core.Type _) = []
    go (Core.Coercion _) = []
    go (Core.Pack _ _ e) = go e
    go (Core.Unpack _ _ scrut body) = go scrut ++ go body

-- | Collect variable names occurring inside 'Core.Type' arguments of a Core expression.
exprTypeVarNames :: Core.CoreExpr -> [Name]
exprTypeVarNames = go
  where
    go (Core.Var _) = []
    go (Core.Lit _) = []
    go (Core.App f a) = go f ++ go a
    go (Core.Lam _ e) = go e
    go (Core.Let (Core.NonRec _ rhs) body) = go rhs ++ go body
    go (Core.Let (Core.Rec ps) body) = concatMap (go . snd) ps ++ go body
    go (Core.Case s _ r alts) =
        go s
            ++ map varName (nonDetEltsUniqSet (tyCoVarsOfType r))
            ++ concatMap (\(Core.Alt _ _ rhs) -> go rhs) alts
    go (Core.Cast e _) = go e
    go (Core.Tick _ e) = go e
    go (Core.Type t) = map varName (nonDetEltsUniqSet (tyCoVarsOfType t))
    go (Core.Coercion _) = []
    go (Core.Pack _ w e) = map varName (nonDetEltsUniqSet (tyCoVarsOfType w)) ++ go e
    go (Core.Unpack _ _ scrut body) = go scrut ++ go body

-- | Split a 'Core.Rec' group into topological strongly connected components, tracking both variable (local and global) and @T:f@ dependencies.
splitRecBinds :: [(Id, Core.CoreExpr)] -> [Core.CoreBind]
splitRecBinds pairs = map toBind (stronglyConnComp nodes)
  where
    keyOf v = idName v
    groupNames = Map.fromList [(idName v, ()) | (v, _) <- pairs]
    srcTcMap =
        Map.fromList $
            [ (tyConName tc, idName v)
            | (v, _) <- pairs
            , Just tc <- [sourceTableId_maybe v]
            ]
    srcNameMap = Map.fromList [("T:" ++ getOccString v, idName v) | (v, _) <- pairs]
    tcDeps tcs =
        [ nm
        | tc <- tcs
        , Just nm <- [Map.lookup (tyConName tc) srcTcMap <|> Map.lookup (getOccString (tyConName tc)) srcNameMap]
        ]
    (<|>) :: Maybe a -> Maybe a -> Maybe a
    Just x <|> _ = Just x
    Nothing <|> y = y
    nodes =
        [ ( (v, rhs)
          , keyOf v
          , [ nm
            | nm <- exprAllVarNames rhs ++ exprTypeVarNames rhs
            , Map.member nm groupNames
            ]
                ++ [ idName w
                   | (w, _) <- pairs
                   , w `elemVarSet` tyFvs
                   ]
                ++ tcDeps (nonDetEltsUniqSet (tyConsOfType (idType v)) ++ exprTyCons rhs)
          )
        | (v, rhs) <- pairs
        , let tyFvs = tyCoVarsOfType (idType v)
        ]
    toBind (AcyclicSCC (v, rhs)) = Core.NonRec v rhs
    toBind (CyclicSCC ps) = Core.Rec ps

-- | Translate a local @let rec@ split into topological SCCs.
trLetRec :: [Bnd] -> [Core.CoreBind] -> Core.CoreExpr -> M Expr
trLetRec env [] body = trExpr env body
trLetRec env (Core.NonRec b rhs : rest) body =
    trNonRecLet env b rhs (foldr Core.Let body rest) (\local -> trLetRec local rest body)
trLetRec env (Core.Rec [(b, rhs)] : rest) body = do
    a <- trLiftedTy env (idType b)
    rhs' <- trBinderRhs (BVar b : env) b rhs
    ELet TMultMany a (EFix a rhs') <$> trLetRec (BVar b : env) rest body
trLetRec env (Core.Rec pairs : rest) body = do
    let vs = map fst pairs
    tys <- mapM (trLiftedTy env . idType) vs
    unless (all (\t -> isJust (I.elaborateTy Zero Zero t)) tys) $
        failM "mutually recursive let with open type"
    owner <- M (\s -> Right (stCurrentOwner s, s))
    let tag = "letrec:" ++ owner ++ ":" ++ intercalate "+" (sort (map getOccString vs))
    d <- allocSynthDecl tag (MkDecl [] [MkCon (map (SField TMultMany) tys)])
    let groupTy = TCon (nat d)
        members = zip vs tys
        tags = map (const TagTm) tys
    rhss <- mapM (trExpr (BGroup d members : env) . snd) pairs
    let groupE = EFix groupTy (ECon (nat d) 0 [] tags [] [] rhss)
    ELet TMultMany groupTy groupE <$> trLetRec (BGroup d members : env) rest body

{- | Translate the top-level bindings of a module with no external unfoldings.
See 'importBindsWithExt'.
-}
importBinds :: [Core.CoreBind] -> Either String Imported
importBinds = importBindsWithExt emptyExtEnv

{- | Translate the top-level bindings of a module with external unfoldings from
'ExtEnv'. Recursive blocks are split into topological SCCs; genuine mutually
recursive groups with closed types are encoded via a tuple fixed point.
-}
importBindsWithExt :: ExtEnv -> [Core.CoreBind] -> Either String Imported
importBindsWithExt = importWithBounds (LiteralBounds (toInteger (minBound :: Int)) (toInteger (maxBound :: Int)) (toInteger (maxBound :: Word)) Nothing) Fam.emptyFamilyEnv

-- | Import Core for the target selected by the GHC driver.
importBindsFor :: Platform -> ExtEnv -> [Core.CoreBind] -> Either String Imported
importBindsFor platform = importBindsForFamilies platform Fam.emptyFamilyEnv

-- | Import ordinary user families against the authentic declarations loaded by GHC.
importBindsForFamilies :: Platform -> Fam.FamilyEnv -> ExtEnv -> [Core.CoreBind] -> Either String Imported
importBindsForFamilies platform = importWithBounds (targetBounds platform)

{- | Return the completed signature and replay bindings on demand. A driver
can release each expression after checking it and its mutation.
-}
importBindsForCheck :: Platform -> Fam.FamilyEnv -> ExtEnv -> [Core.CoreBind] -> Either String (Sig, [Either String Binding])
importBindsForCheck platform families ext binds = do
    res <- importBindsForCheckNamed Nothing platform families ext binds
    Right (cirSig res, map (fmap snd) (cirBindings res))

-- | Like 'importBindsForFamilies', returning canonical 'DeclKey's and 'GlobalKey's.
importBindsForFamiliesNamed ::
    Maybe ModuleName ->
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    [Core.CoreBind] ->
    Either String CheckImportResult
importBindsForFamiliesNamed mMod platform families ext binds = do
    let (initial, groups) = prepareImport mMod (targetBounds platform) families ext binds
        M run = do
            bs <- go [] groups
            sig <- currentSig
            dks <- M (\s -> Right (stDeclKeys s, s))
            norms <- M (\s -> Right (stFamilyNormalizations s, s))
            let missing = [i | i <- [0 .. length sig - 1], not (IntMap.member i dks)]
            unless (null missing) $
                failM ("importer bug: missing DeclKey for declarations " ++ show missing)
            pure
                CheckImportResult
                    { cirSig = sig
                    , cirDeclKeys = dks
                    , cirFamilyNormalizations = norms
                    , cirBindings = map Right bs
                    }
    fst <$> run initial
  where
    go _ [] = pure []
    go env (group : rest) = do
        (here, next) <- importGroup env group
        (here ++) <$> go next rest

-- | Like 'importBindsForCheck', returning canonical 'DeclKey's and 'GlobalKey's.
importBindsForCheckNamed ::
    Maybe ModuleName ->
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    [Core.CoreBind] ->
    Either String CheckImportResult
importBindsForCheckNamed mMod platform families ext binds = do
    let (initial, groups) = prepareImport mMod (targetBounds platform) families ext binds
        M discover = collectForCheck [] [] groups
    fst <$> discover initial

{- | Like 'importBindsForCheck', but seeds the declaration signature, canonical
declaration keys, and initial binding telescope from pre-linked upstream
@.ohs@ v4 modules. Upstream bindings whose module, name, and kernel type match
GHC's 'Id' are bound in the base telescope so downstream bindings reference
them directly by de Bruijn variable instead of re-inlining their Core bodies
from @.hi@.
-}
importBindsForCheckWithUpstream ::
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    UpstreamEnv ->
    [Core.CoreBind] ->
    Either String (Sig, [Either String Binding])
importBindsForCheckWithUpstream platform families ext up binds = do
    res <- importBindsForCheckWithUpstreamNamed Nothing platform families ext up binds
    Right (cirSig res, map (fmap snd) (cirBindings res))

-- | Like 'importBindsForCheckWithUpstream', returning canonical 'DeclKey's and 'GlobalKey's.
importBindsForCheckWithUpstreamNamed ::
    Maybe ModuleName ->
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    UpstreamEnv ->
    [Core.CoreBind] ->
    Either String CheckImportResult
importBindsForCheckWithUpstreamNamed mMod platform families ext up binds
    | null (ueSig up) && null (ueBindings up) = importBindsForCheckNamed mMod platform families ext binds
    | otherwise = do
        let (initial0, groups) = prepareImport mMod (targetBounds platform) families ext binds
            upSig = ueSig up
            upLen = length upSig
            upKeys = ueDeclKeys up
            upIndex = Map.fromList [(k, i) | (i, k) <- IntMap.toList upKeys]
            initial =
                initial0
                    { stIndex = upIndex
                    , stDeclKeys = upKeys
                    , stDecls = Map.fromList (zip [0 ..] upSig)
                    , stNext = upLen
                    , stProxyDecl = Map.lookup DKProxy upIndex
                    }
            M discover = do
                env0 <- initUpstreamEnv ext up binds
                collectForCheck [] env0 groups
        fst <$> discover initial

collectForCheck :: [ReplayGroup] -> [Bnd] -> [Core.CoreBind] -> M CheckImportResult
collectForCheck plans _ [] = do
    sig <- currentSig
    dks <- M (\s -> Right (stDeclKeys s, s))
    norms <- M (\s -> Right (stFamilyNormalizations s, s))
    let missing = [i | i <- [0 .. length sig - 1], not (IntMap.member i dks)]
    unless (null missing) $
        failM ("importer bug: missing DeclKey for declarations " ++ show missing)
    pure
        CheckImportResult
            { cirSig = sig
            , cirDeclKeys = dks
            , cirFamilyNormalizations = norms
            , cirBindings = concatMap replay (reverse plans)
            }
  where
    replay (RejectedRows rows) = map Right rows
    replay (ReimportGroup before env group) =
        let M step = importGroup env group
         in case step before of
                Left err -> [Left err]
                Right ((rows, _), _) -> map Right rows
collectForCheck plans env (group : rest) = do
    before <- M (\st -> Right (st, st))
    (rows, next) <- importGroup env group
    let plan
            | all (outside . snd) rows = RejectedRows rows
            | otherwise = ReimportGroup before env group
    plan `seq` collectForCheck (plan : plans) next rest
  where
    outside (Binding _ _ (Left _) _) = True
    outside _ = False

-- | Run an importer action without keeping any state updates.
peekM :: M a -> M (Either String a)
peekM (M m) = M $ \s -> case m s of
    Left err -> Right (Left err, s)
    Right (a, _) -> Right (Right a, s)

-- | Collect all module-qualified 'Id's referenced inside a Core expression.
exprGlobalIds :: Core.CoreExpr -> [Id]
exprGlobalIds = go
  where
    go (Core.Var v) = [v | isJust (nameModule_maybe (idName v))]
    go (Core.Lit _) = []
    go (Core.App f a) = go f ++ go a
    go (Core.Lam _ e) = go e
    go (Core.Let (Core.NonRec _ rhs) body) = go rhs ++ go body
    go (Core.Let (Core.Rec ps) body) = concatMap (go . snd) ps ++ go body
    go (Core.Case s _ _ alts) = go s ++ concatMap (\(Core.Alt _ _ rhs) -> go rhs) alts
    go (Core.Cast e _) = go e
    go (Core.Tick _ e) = go e
    go (Core.Type _) = []
    go (Core.Coercion _) = []
    go (Core.Pack _ _ e) = go e
    go (Core.Unpack _ _ scrut body) = go scrut ++ go body

-- | Build the initial base telescope from pre-linked upstream @.ohs@ bindings.
initUpstreamEnv :: ExtEnv -> UpstreamEnv -> [Core.CoreBind] -> M [Bnd]
initUpstreamEnv ext up binds = do
    let flatBinds = Core.flattenBinds binds
        allCands =
            Map.elems (extIds ext)
                ++ Map.elems (extSourceTcs ext)
                ++ concatMap (exprGlobalIds . snd) flatBinds
        byModOcc =
            Map.map dedupIds $
                Map.fromListWith
                    (++)
                    [ ((moduleNameString (moduleName m), getOccString v), [v])
                    | v <- allCands
                    , isNothing (isDataConWorkId_maybe v)
                    , Just m <- [nameModule_maybe (idName v)]
                    ]
        matchedCands =
            [ v
            | ub <- ueBindings up
            , v <- Map.findWithDefault [] (ubModule ub, ubName ub) byModOcc
            ]
        downTypeTcs =
            Set.fromList
                ( map
                    tyConName
                    ( concatMap (nonDetEltsUniqSet . tyConsOfType . idType . fst) flatBinds
                        ++ concatMap (exprTyCons . snd) flatBinds
                        ++ concatMap (exprCoTyCons True . snd) flatBinds
                        ++ concatMap (nonDetEltsUniqSet . tyConsOfType . idType) matchedCands
                    )
                )
    (env0, _) <- foldM (pushUpstream byModOcc downTypeTcs) ([], 0) (ueBindings up)
    M (\s -> Right (env0, s{stTopEnv = env0}))
  where
    dedupIds = go Set.empty
      where
        go _ [] = []
        go seen (v : vs)
            | idName v `Set.member` seen = go seen vs
            | otherwise = v : go (Set.insert (idName v) seen) vs

    findMatchingId env ub cands = go cands
      where
        go [] = pure Nothing
        go (v : vs) = do
            res <- peekM (trTy env (idType v))
            case res of
                Right ty' | ty' == ubType ub -> pure (Just v)
                _ -> go vs

    pushUpstream byModOcc downTypeTcs (env, depth) ub = do
        M (\s -> Right ((), s{stTopEnv = env}))
        let cands = Map.findWithDefault [] (ubModule ub, ubName ub) byModOcc
        mv <- findMatchingId env ub cands
        let value = case mv of
                Just v
                    | not (ubAssumed ub)
                    , Just tc <- sourceTableId_maybe v
                    , tyConName tc `Set.member` downTypeTcs
                    , Just body <- ubBody ub ->
                        BUpDef v depth body
                    | otherwise -> BVar v
                Nothing -> case ubKey ub of
                    GKBinding m nm -> BUpSlot m nm (ubType ub)
                    GKGroup{} -> BAnon
        -- See Note [Transparent source-table rows].
        pure $
            if ubTransparent ub
                then case (mv, ubBody ub) of
                    (Just v, Just body) -> (BTransparent (Just (idName v)) (ubType ub) body : BVar v : env, depth + 2)
                    -- A group row has no Id. See Note [Transparent groups].
                    (Nothing, Just body) | GKGroup{} <- ubKey ub -> (BTransparent Nothing (ubType ub) body : BAnon : env, depth + 2)
                    -- An unmatched upstream binding keeps a 'BUpSlot' value slot so Form A declarations work under lazy EPS loading.
                    (Nothing, Just body) | GKBinding m nm <- ubKey ub -> (BTransparent Nothing (ubType ub) body : BUpSlot m nm (ubType ub) : env, depth + 2)
                    (Nothing, Nothing) | GKBinding m nm <- ubKey ub -> (BAnon : BUpSlot m nm (ubType ub) : env, depth + 2)
                    _ -> (BAnon : BAnon : env, depth + 2)
                else (value : env, depth + 1)

-- | Keep established skips. Regenerate accepted expressions in their original scope.
data ReplayGroup = RejectedRows [(GlobalKey, Binding)] | ReimportGroup St [Bnd] Core.CoreBind

-- | Read the machine width from the target of the imported Core.
targetIntWidth :: Platform -> IntWidth
targetIntWidth platform = case platformWordSize platform of
    PW4 -> Int32Bits
    PW8 -> Int64Bits

-- | Target widths for Core literals.
targetBounds :: Platform -> LiteralBounds
targetBounds platform = LiteralBounds (platformMinInt platform) (platformMaxInt platform) (platformMaxWord platform) (Just (targetIntWidth platform))

-- | Use the target ranges for raw Int# and Word# literals.
importWithBounds :: LiteralBounds -> Fam.FamilyEnv -> ExtEnv -> [Core.CoreBind] -> Either String Imported
importWithBounds bounds families ext binds = do
    let (initial, groups) = prepareImport Nothing bounds families ext binds
        M run = do
            bs <- go [] groups
            sig <- currentSig
            pure (Imported sig (map snd bs))
    fst <$> run initial
  where
    go _ [] = pure []
    go env (group : rest) = do
        (here, next) <- importGroup env group
        (here ++) <$> go next rest

-- | Split the source groups, order bindings before declarations that abstract them, and initialize declaration tables.
prepareImport :: Maybe ModuleName -> LiteralBounds -> Fam.FamilyEnv -> ExtEnv -> [Core.CoreBind] -> (St, [Core.CoreBind])
prepareImport mMod bounds families ext binds =
    ( St
        modName
        Map.empty
        IntMap.empty
        Map.empty
        0
        ""
        (externalGroups ext)
        Map.empty
        Map.empty
        Map.empty
        Set.empty
        Map.empty
        Set.empty
        Map.empty
        Nothing
        families
        Set.empty
        ext
        localDefs
        localSourceTcs
        []
        bounds
        pinned
        False
        Map.empty
        []
        IntMap.empty
    , orderedBinds
    )
  where
    modName =
        fromMaybe
            ( fromMaybe "" $
                listToMaybe
                    [ moduleNameString (moduleName m)
                    | (v, _) <- Core.flattenBinds binds
                    , Just m <- [nameModule_maybe (idName v)]
                    ]
            )
            mMod
    splitBinds = concatMap splitTop binds
    localDefs =
        Map.fromList
            [ (idName v, (v, rhs, isRec))
            | b <- splitBinds
            , (v, rhs, isRec) <- case b of
                Core.NonRec v rhs -> [(v, rhs, False)]
                Core.Rec [(v, rhs)] -> [(v, rhs, True)]
                Core.Rec _ -> []
            , not (maybe False (isUnaryClassTyCon . classTyCon) (isClassOpId_maybe v))
            ]
    localGroupSourceTcs =
        Map.fromList
            [ (tyConName tc, v)
            | Core.Rec pairs@(_ : _ : _) <- splitBinds
            , all (isJust . sourceTableId_maybe . fst) pairs
            , (v, _) <- pairs
            , Just tc <- [sourceTableId_maybe v]
            ]
    localSourceTcs =
        Map.union
            ( Map.fromList
                [ (tyConName tc, v)
                | (v, _, _) <- Map.elems localDefs
                , Just tc <- [sourceTableId_maybe v]
                ]
            )
            localGroupSourceTcs
    pinned = pinnedSourceDefs families localDefs localSourceTcs splitBinds
    orderedBinds = orderBindsForSlots families pinned splitBinds
    splitTop (Core.Rec pairs) = splitRecBinds pairs
    splitTop b = [b]

{- | Topologically order top-level binding groups so every unpinned local
source-table function precedes any binding that mentions a Form A declaration
abstracting it, preserving original source order whenever unconstrained.
-}
orderBindsForSlots :: Fam.FamilyEnv -> Set.Set Name -> [Core.CoreBind] -> [Core.CoreBind]
orderBindsForSlots families pinned binds =
    let indexed = zip [0 :: Int ..] binds
        n = length binds
        bindPairs (Core.NonRec v rhs) = [(v, rhs)]
        bindPairs (Core.Rec ps) = ps
        ownerOf =
            Map.fromList
                [ (idName v, i)
                | (i, b) <- indexed
                , (v, _) <- bindPairs b
                ]
        srcTcOwner =
            Map.fromList
                [ (tyConName tc, i)
                | (i, b) <- indexed
                , (v, _) <- bindPairs b
                , Just tc <- [sourceTableId_maybe v]
                ]
        unpinnedSrcTcOwner =
            Map.fromList
                [ (tyConName tc, i)
                | (i, b) <- indexed
                , (v, _) <- bindPairs b
                , not (idName v `Set.member` pinned)
                , Just tc <- [sourceTableId_maybe v]
                ]
        unpinnedOwnerOf =
            Map.fromList
                [ (idName v, i)
                | (i, b) <- indexed
                , (v, _) <- bindPairs b
                , not (idName v `Set.member` pinned)
                ]
        declTypes tc =
            map tyVarKind (tyConTyVars tc)
                ++ [tyConResKind tc]
                ++ if isTypeFamilyTyCon tc
                    then case Fam.lookupFamily families tc of
                        Right decl -> concat [coAxBranchRHS br : coAxBranchLHS br | (_, br) <- Fam.familyBranches decl]
                        Left _ -> lambdaDeclTypes families tc
                    else
                        if isNewTyCon tc
                            then [newTyConInstRhs tc (map R.TyVarTy (tyConTyVars tc))]
                            else
                                if isAlgTyCon tc
                                    then map (idType . dataConWorkId) (tyConDataCons tc)
                                    else []
        declTcs seen [] = seen
        declTcs seen (tc : rest)
            | tyConName tc `Map.member` seen = declTcs seen rest
            | otherwise =
                declTcs
                    (Map.insert (tyConName tc) tc seen)
                    (concatMap (nonDetEltsUniqSet . tyConsOfType) (declTypes tc) ++ rest)
        slotOwnersInTy t =
            let (tcApps, fvs, coTys) = typeSlotRefs t
                fromTcs = [j | (tc, _) <- tcApps, Just j <- [Map.lookup (tyConName tc) unpinnedSrcTcOwner]]
                fromVars = [j | v <- fvs, isId v, Just j <- [Map.lookup (idName v) unpinnedOwnerOf]]
             in fromTcs ++ fromVars ++ concatMap slotOwnersInTy coTys
        predsOf (i, b) =
            let ps = bindPairs b
                usedTcs =
                    concat
                        [ nonDetEltsUniqSet (tyConsOfType (idType v)) ++ exprTyCons rhs ++ exprCoTyCons True rhs
                        | (v, rhs) <- ps
                        ]
                directVars = [j | (_, rhs) <- ps, nm <- exprAllVarNames rhs, Just j <- [Map.lookup nm ownerOf], j /= i]
                directTyVars = [j | (v, _) <- ps, w <- nonDetEltsUniqSet (tyCoVarsOfType (idType v)), Just j <- [Map.lookup (varName w) ownerOf], j /= i]
                directTcs = [j | tc <- usedTcs, Just j <- [Map.lookup (tyConName tc) srcTcOwner], j /= i]
                declSlots =
                    [ j
                    | tc <- Map.elems (declTcs Map.empty usedTcs)
                    , t <- declTypes tc
                    , j <- slotOwnersInTy t
                    , j /= i
                    ]
             in Set.fromList (directVars ++ directTyVars ++ directTcs ++ declSlots)
        predSets = [(i, predsOf ib) | ib@(i, _) <- indexed]
        inDeg0 = IntMap.fromList [(i, Set.size ps) | (i, ps) <- predSets]
        revEdges =
            IntMap.fromListWith
                (++)
                [(p, [i]) | (i, ps) <- predSets, p <- Set.toList ps]
        ready0 = Set.fromList [i | (i, deg) <- IntMap.toList inDeg0, deg == 0]
        kahn ready inDeg emitted acc
            | Set.null ready = reverse acc ++ [i | i <- [0 .. n - 1], not (i `Set.member` emitted)]
            | otherwise =
                let (i, ready1) = Set.deleteFindMin ready
                    (ready2, inDeg') =
                        foldl
                            ( \(rAcc, dAcc) nxt ->
                                let deg' = IntMap.findWithDefault 1 nxt dAcc - 1
                                    dAcc' = IntMap.insert nxt deg' dAcc
                                    rAcc' = if deg' == 0 then Set.insert nxt rAcc else rAcc
                                 in (rAcc', dAcc')
                            )
                            (ready1, inDeg)
                            (IntMap.findWithDefault [] i revEdges)
                 in kahn ready2 inDeg' (Set.insert i emitted) (i : acc)
        bindArr = IntMap.fromList indexed
     in [bindArr IntMap.! i | i <- kahn ready0 inDeg0 Set.empty []]

{- | The names of the members of the mutually recursive groups of a module
that have a member without a source table, of each local source-table
function reduced by an axiom coercion inside a declaration of the signature
('declCoRoots', Open Point 2a fast path), and of each local source-table
function in the reference component of these. The component links the
references of these definitions (in types, bodies and coercions) in both
directions. The functions in this set stay 'BDef' rows. See Note
[Transparent source-table rows], Note [Transparent groups], and Note
[Form A declarations over slots].
-}
pinnedSourceDefs :: Fam.FamilyEnv -> Map.Map Name (Id, Core.CoreExpr, Bool) -> Map.Map Name Id -> [Core.CoreBind] -> Set.Set Name
pinnedSourceDefs families localDefs localSourceTcs binds = reach Set.empty (opaqueGroupNames ++ declCoRoots)
  where
    groupPairs = [(v, rhs) | Core.Rec pairs@(_ : _ : _) <- binds, (v, rhs) <- pairs]
    groupNames = Set.fromList (map (idName . fst) groupPairs)
    -- A group with a member without a source table is not a transparent
    -- group. See Note [Transparent groups].
    opaqueGroupNames =
        [ idName v
        | Core.Rec pairs@(_ : _ : _) <- binds
        , not (all (isJust . sourceTableId_maybe . fst) pairs)
        , (v, _) <- pairs
        ]
    singlePairs = [(v, rhs) | (v, rhs, _) <- Map.elems localDefs, isJust (sourceTableId_maybe v)]
    nodes = Set.union groupNames (Set.fromList (map (idName . fst) singlePairs))
    nodeTcs =
        Map.union
            localSourceTcs
            (Map.fromList [(tyConName tc, v) | (v, _) <- groupPairs, Just tc <- [sourceTableId_maybe v]])
    refs v rhs =
        [ idName f
        | tc <- nonDetEltsUniqSet (tyConsOfType (idType v)) ++ exprTyCons rhs ++ exprCoTyCons True rhs
        , Just f <- [Map.lookup (tyConName tc) nodeTcs]
        ]
            ++ [nm | nm <- exprAllVarNames rhs, nm `Set.member` nodes]
    links =
        Map.fromListWith
            (++)
            (concat [[(idName v, [r]), (r, [idName v])] | (v, rhs) <- singlePairs ++ groupPairs, r <- refs v rhs])
    reach seen [] = seen
    reach seen (nm : rest)
        | nm `Set.member` seen = reach seen rest
        | otherwise = reach (Set.insert nm seen) (Map.findWithDefault [] nm links ++ rest)
    -- See Note [Form A declarations over slots] (Open Point 2a fast path).
    declCoRoots =
        [ idName f
        | tc <- Map.elems (declTcs Map.empty (concat [nonDetEltsUniqSet (tyConsOfType (idType v)) ++ exprTyCons rhs ++ exprCoTyCons True rhs | (v, rhs) <- Core.flattenBinds binds]))
        , t <- declTypes tc
        , tc' <- typeCoRuleTyCons t
        , Just f <- [Map.lookup (tyConName tc') nodeTcs]
        ]
    declTcs seen [] = seen
    declTcs seen (tc : rest)
        | tyConName tc `Map.member` seen = declTcs seen rest
        | otherwise = declTcs (Map.insert (tyConName tc) tc seen) (concatMap (nonDetEltsUniqSet . tyConsOfType) (declTypes tc) ++ rest)
    declTypes tc =
        map tyVarKind (tyConTyVars tc)
            ++ [tyConResKind tc]
            ++ if isTypeFamilyTyCon tc
                then case Fam.lookupFamily families tc of
                    Right decl -> concat [coAxBranchRHS br : coAxBranchLHS br | (_, br) <- Fam.familyBranches decl]
                    Left _ -> lambdaDeclTypes families tc
                else
                    if isNewTyCon tc
                        then [newTyConInstRhs tc (map R.TyVarTy (tyConTyVars tc))]
                        else
                            if isAlgTyCon tc
                                then map (idType . dataConWorkId) (tyConDataCons tc)
                                else []

{- Note [Certifying an exposed existential selector]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The two private binders remain in scope while translating the producer.
Use the actual body of the unary observer. Require its source package to
be its formal argument and its ordinary case to demand the bound field.
Check the producer and the observer separately in the kernel. A finite
certificate selects the constructor and checks the independent outer
result. Keep the original lazy package binding in the returned term.
-}

{- | Resolve aliases only in the two function positions of a selector or its producer.
Substitution through an unrelated retained index can be undefined in GHC.
-}
selectorAliases :: Core.CoreExpr -> Core.CoreExpr
selectorAliases original = collect [] original
  where
    collect aliases (Core.Let (Core.NonRec alias (Core.Var owner)) body)
        | Var.isNonCoVarId alias && Var.isNonCoVarId owner
        , not (isJoinId alias || isJoinId owner)
        , alias /= owner && idType alias `eqType` idType owner
        , alias `notElem` map fst aliases =
            collect ((alias, fromMaybe owner (lookup owner aliases)) : aliases) body
    collect [] _ = original
    collect aliases expr =
        let (params, body) = Core.collectBinders expr
            change bound app = case Core.collectArgs app of
                (Core.Var v, args)
                    | v `notElem` bound
                    , Just target <- lookup v aliases
                    , target `notElem` bound ->
                        Just (Core.mkApps (Core.Var target) args)
                _ -> Nothing
            revised = case body of
                Core.Unpack w field p (Core.App observer pack@Core.Pack{}) -> do
                    observer' <- change (w : field : params) observer
                    pure (Core.Unpack w field p (Core.App observer' pack))
                Core.App fun arg ->
                    let fun' = change params fun
                        arg' = case arg of Core.App{} -> change params arg; _ -> Nothing
                     in case (fun', arg') of
                            (Nothing, Nothing) -> Nothing
                            _ -> Just (Core.App (fromMaybe fun fun') (fromMaybe arg arg'))
                _ -> Nothing
         in case Core.mkLams params <$> revised of
                Just result | let used = exprFreeVars result, all (\(v, _) -> not (v `elemVarSet` used)) aliases -> result
                _ -> original

-- | Try the checked selector on an independent ordinary binding.
trScopedSelector :: Bool -> Core.CoreExpr -> M (Maybe Expr)
trScopedSelector named initial = case Core.collectBinders rhs of
    (params, src@(Core.Unpack w field p (Core.App (Core.Var selector) producer@(Core.Pack _ _ _))))
        | ordinaryParams rhs
        , isTyVar w && Var.isNonCoVarId field && not (isJoinId field || isJoinId selector)
        , selector `notElem` params
        , R.ExistsTy _ schemaVar schemaBody <- coreFullView (exprType p)
        , varType w `eqType` varType schemaVar
        , idType field `eqType` TySubst.substTyWith [schemaVar] [R.TyVarTy w] schemaBody -> do
            template <- selectorTemplate [] selector
            case template of
                Just (Core.Lam arg obs@(Core.Unpack _ payload (Core.Var owner) (Core.Case (Core.Var forced) _ _ _)))
                    | owner == arg && forced == payload
                    , Var.isNonCoVarId arg && not (isJoinId arg)
                    , exprType producer `eqType` idType arg
                    , exprType obs `eqType` exprType src -> do
                        (env, ctx, domains) <- foldM parameter ([], [], []) params
                        input <- trTy env (exprType p)
                        output <- trTy env (idType arg)
                        orig <- trExpr env p
                        packed <- trExpr (BVar field : BVar w : env) producer
                        frame <- trExpr (BPackage arg : env) obs
                        result <- trTy env (exprType src)
                        when named $ case prefixes orig packed frame of
                            Just (Prefixes runtime nominal) -> runtime `seq` nominal `seq` pure ()
                            Nothing -> failM "named selector: its package argument recurs under an alternative"
                        sig <- currentSig
                        case Kernel.wfSig sig of
                            Just ws -> case certifySelector (nat 32) sig (Kernel.checkedRolesOf sig ws) ctx input orig output packed frame result of
                                Just (Certified (D.Is outer) _ _ _ _ _ _) ->
                                    pure (Just (foldl (flip (ELam ModeP TMultMany)) (ELet TMultMany input orig (shiftE Zero outer)) domains))
                                _ -> failM "scoped selector: the kernel rejects the producer, observer, or finite local trace"
                            _ -> failM "scoped selector: invalid declaration signature"
                _ -> pure Nothing
    _ -> pure Nothing
  where
    rhs = selectorAliases initial
    ordinaryParams (Core.Lam v body) = Var.isNonCoVarId v && not (isJoinId v || isRetained v body) && ordinaryParams body
    ordinaryParams _ = True
    parameter (env, ctx, domains) v = do
        a <- trLiftedTy env (idType v)
        pure (BVar v : env, D.ETerm a : ctx, a : domains)

-- | Recover a concrete nonrecursive definition, following only type-correct aliases.
selectorTemplate :: [Name] -> Id -> M (Maybe Core.CoreExpr)
selectorTemplate seen v
    | idName v `elem` seen = pure Nothing
    | otherwise = do
        local <- M (\st -> Right (Map.lookup (idName v) (stLocalDefs st), st))
        body <- case local of
            Just (_, def, False) -> pure (Just def)
            Just{} -> pure Nothing
            Nothing -> lookupExtUnfolding v
        case body of
            Just def | exprType def `eqType` idType v -> case selectorAliases def of
                Core.Var next -> selectorTemplate (idName v : seen) next
                exposed -> pure (Just exposed)
            _ -> pure Nothing

-- | Expose both sides of an ordinary call before replaying its checked selector.
namedSelector :: Core.CoreExpr -> M (Maybe Expr)
namedSelector rhs = case Core.collectBinders (selectorAliases rhs) of
    (params, Core.App obs@(Core.Var observer) input)
        | observer `notElem` params && not (isJoinId observer)
        , not (Core.isTyCoArg input)
        , R.ExistsTy{} <- coreFullView (exprType input) -> do
            unpacked <- expose params obs [] input
            case unpacked of
                Just (Core.Unpack w field p constructor@Core.Pack{})
                    | w /= observer && field /= observer ->
                        trScopedSelector True (Core.mkLams params (Core.Unpack w field p (Core.App obs constructor)))
                _ -> pure Nothing
    _ -> pure Nothing
  where
    expose params obs seen input
        | (Core.Var owner, args) <- Core.collectArgs input
        , owner `notElem` params && idName owner `notElem` seen && not (isJoinId owner) = do
            def <- selectorTemplate [] owner
            case def of
                Just body
                    | null args
                    , Core.App{} <- body ->
                        expose params obs (idName owner : seen) body
                    | (binders, body0@Core.Unpack{}) <- Core.collectBinders body
                    , length binders == length args
                    , all Var.isNonCoVarId binders
                    , and (zipWith argumentFits args (applyTypeToArgHoles TySubst.emptySubst (idType owner) args)) ->
                        let names = mkInScopeSet (exprsFreeVars (obs : body : args))
                            applied = CoreSubst.substExpr (CoreSubst.mkOpenSubst names (zip binders args)) body0
                         in pure (if exprType applied `eqType` exprType input then Just applied else Nothing)
                _ -> pure Nothing
        | otherwise = pure Nothing

-- | Errors from 'withSharedWrapper' that cannot succeed by retrying without the sharing wrapper.
isFatalImportError :: String -> Bool
isFatalImportError err =
    any
        (`isPrefixOf` err)
        [ "polymorphic imported recursive group"
        , "free or imported variable: patError"
        , "unsaturated promoted constructor:"
        , "imported proof group outside the subset:"
        , "withheld or uninterpreted function in a type:"
        , "outside the subset: Phase-2"
        ]

-- | Translate one strongly connected component and extend the source environment.
importGroup :: [Bnd] -> Core.CoreBind -> M ([(GlobalKey, Binding)], [Bnd])
importGroup env (Core.NonRec v rhs)
    | Size.isSizeEvidencePredTy (idType v) = pure ([], env)
    | Just cls <- isClassOpId_maybe v
    , isUnaryClassTyCon (classTyCon cls) = do
        M (\s -> Right ((), s{stCurrentOwner = getOccString v, stTopEnv = env}))
        curMod <- M (\s -> Right (stModuleName s, s))
        ty <- tryM (trTy env (idType v))
        e <- tryM (classOpApp env cls v [] [])
        let gk = GKBinding (nameModOf curMod (idName v)) (getOccString v)
        pure ([(gk, Binding (getOccString v) ty e False)], pushNoDef v ty env)
    | otherwise = do
        M (\s -> Right ((), s{stCurrentOwner = getOccString v, stTopEnv = env}))
        curMod <- M (\s -> Right (stModuleName s, s))
        ty0 <- tryM (trTy env (idType v))
        (ty, e) <- case ty0 of
            Left err | isFatalImportError err -> pure (ty0, Left err)
            _ -> do
                named <- tryM (namedSelector rhs)
                case named of
                    Right (Just checked) -> pure (ty0, Right checked)
                    _ -> do
                        wrapped <- tryM (withSharedWrapper env [idType v] [rhs] (\env' -> trBinderRhs env' v rhs))
                        case wrapped of
                            Right _ -> do
                                ty1 <- tryM (trTy env (idType v))
                                pure (ty1, wrapped)
                            Left err
                                | isFatalImportError err -> pure (ty0, Left err)
                                | otherwise -> do
                                    ordinary <- tryM (trBinderRhs env v rhs)
                                    res <- case ordinary of
                                        Right _ -> pure ordinary
                                        Left _ -> do
                                            fused <- tryM (trScopedSelector False rhs)
                                            pure $ case fused of
                                                Right (Just value) -> Right value
                                                Right Nothing -> ordinary
                                                Left ferr -> Left ferr
                                    pure (ty0, res)
        transparent <- isTransparentRow v ty e
        let gk = GKBinding (nameModOf curMod (idName v)) (getOccString v)
        pure ([(gk, Binding (getOccString v) ty e transparent)], push v rhs False ty e transparent env)
importGroup env (Core.Rec [(v, rhs)])
    | Just cls <- isClassOpId_maybe v
    , isUnaryClassTyCon (classTyCon cls) = do
        M (\s -> Right ((), s{stCurrentOwner = getOccString v, stTopEnv = env}))
        curMod <- M (\s -> Right (stModuleName s, s))
        ty <- tryM (trTy env (idType v))
        e <- tryM (classOpApp env cls v [] [])
        let gk = GKBinding (nameModOf curMod (idName v)) (getOccString v)
        pure ([(gk, Binding (getOccString v) ty e False)], pushNoDef v ty env)
    | otherwise = do
        M (\s -> Right ((), s{stCurrentOwner = getOccString v, stTopEnv = env}))
        curMod <- M (\s -> Right (stModuleName s, s))
        ty0 <- tryM (trTy env (idType v))
        (ty, e) <- case ty0 of
            Left err -> pure (ty0, Left err)
            Right a -> do
                wrapped <-
                    tryM
                        ( withSharedWrapper env [idType v] [rhs] $ \senv -> do
                            a' <- trTy senv (idType v)
                            EFix a' <$> trBinderRhs (BVar v : senv) v rhs
                        )
                case wrapped of
                    Right _ -> do
                        ty1 <- tryM (trTy env (idType v))
                        pure (ty1, wrapped)
                    Left err
                        | isFatalImportError err -> pure (ty0, Left err)
                        | otherwise -> do
                            e0 <- tryM (EFix a <$> trBinderRhs (BVar v : env) v rhs)
                            pure (ty0, e0)
        transparent <- isTransparentRow v ty e
        let gk = GKBinding (nameModOf curMod (idName v)) (getOccString v)
        pure ([(gk, Binding (getOccString v) ty e transparent)], push v rhs True ty e transparent env)
importGroup env (Core.Rec pairs) = do
    let vs = map fst pairs
        sortedOccs = sort (map getOccString vs)
    M (\s -> Right ((), s{stCurrentOwner = intercalate "+" sortedOccs, stTopEnv = env}))
    curMod <- M (\s -> Right (stModuleName s, s))
    let gKey = GKGroup curMod sortedOccs
        mKey v = GKBinding (nameModOf curMod (idName v)) (getOccString v)
    tys <- mapM (tryM . trTy env . idType) vs
    case sequence tys of
        Left err -> do
            -- Each member type is at the row of its member. A member with a
            -- type takes one entry.
            let atRows = snd (mapAccumL (\k ty -> either (\e -> (k, Left e)) (\t -> (k + 1, Right (shiftTyN k t))) ty) 0 tys)
                here = [(mKey v, Binding (getOccString v) ty (Left err) False) | (v, ty) <- zip vs atRows]
                env' = foldl (\acc (v, ty) -> pushNoDef v ty acc) env (zip vs tys)
            pure (here, env')
        Right tys' -> do
            let groupName = intercalate "+" (map getOccString vs)
                closed = all (\t -> isJust (I.elaborateTy Zero Zero t)) tys'
            pinned <- M (\st -> Right (any ((`Set.member` stPinnedDefs st) . idName) vs, st))
            if all (isJust . sourceTableId_maybe) vs && not pinned && closed
                then importTransparentGroup env pairs tys' groupName gKey mKey
                else importOpaqueGroup env pairs tys' closed groupName gKey mKey

{- Note [Transparent groups]
~~~~~~~~~~~~~~~~~~~~~~~~~~~
A mutually recursive group of source-table functions is a transparent group
(PLAN.md, "Cross-module .ohs imports", increment 6, layout L1). Its rows are
transparent rows (Note [Transparent source-table rows]):
  * The group row: the value g and the equation
    g ~ EFix T (MkT rhs_1 ... rhs_n). The declaration T has one constructor
    with a field for each member ('buildPlainGroup'). In rhs_j, a call of
    member k is proj_k of the binder of the fixed point.
  * Then for each member f_j, in the order of the group: the value f_j and
    the equation f_j ~ proj_j g.
The rows keep the shape of the source: one recursive binding, and members
that are projections of it. Each member keeps its name and its own equation,
as each member has its own source table in the fork. The group row has no
Id, so its equation slot is a 'BTransparent' without a name, above a 'BAnon'
value slot. 'pushUpstream' binds a 'GKGroup' transparent row of a @--dep@
module in the same way.

Reductions. 'unfoldSharedAxiom' proves a reduction of f_j with the member
equation, then 'unfoldGroupMember' unrolls g once with the group equation,
as for a recursive transparent row, and steps proj_j to field j in exactly
@1 + n@ kernel steps. In the result, each recursive call is proj_k g.
'replaceGroupMembersCo' rewrites each slot f_k on the other side to proj_k g
with the member equation, so the two sides can join. Thus each copy of a body
stays in a coercion that starts at an equation slot.

Which groups. A group is transparent when each member has a source table,
no member is pinned, and the member types are closed. A group with a member
without a source table stays a root of 'pinnedSourceDefs', so the functions
that it uses stay copies too. A transparent group uses 'buildPlainGroup',
which builds the plain fixed point while preserving external 'SKGroupTuple'
sharing once per referenced group in each method. If the group fails, its
members are assumed rows. They do not become copies.

Open member types. The fork gives a function whose type mentions a function
an uncertified table ('UninterpTableId'), and 'sourceTableId_maybe' gives
Nothing for it. So a group with open member types (Note [Groups over
slots]) has a member without a source table, and it stays a group of 3c. If
the fork certifies such tables, a transparent group can take its
declaration from 'buildOpenGroup', and the member rows shift as in 3c.

Other layouts. The reason for L1 over member-only rows with body
proj_j (EFix ...) (L2) is the fold-back, not cost: L2 still needs the member
equations to fold proj_k (EFix ...) back to f_k, so L2 is not simpler, and
L1 also binds a shared group value. A group row without member entries (L3)
drops the member names from types and leaves exported members without rows.
When Slice 11f adds a native recursive group of several bindings (thesis,
section 5.13.1, letrec), that native form replaces L1's encoding.
-}

{- | Translate a mutually recursive group of source-table functions as a
transparent group: the group row, then a transparent row for each member. If
the group fails, its members are assumed rows. See Note [Transparent groups].
-}
importTransparentGroup ::
    [Bnd] ->
    [(Id, Core.CoreExpr)] ->
    [Ty] ->
    String ->
    GlobalKey ->
    (Id -> GlobalKey) ->
    M ([(GlobalKey, Binding)], [Bnd])
importTransparentGroup env pairs tys' groupName gKey mKey = do
    let vs = map fst pairs
    groupRes <- tryM (buildPlainGroup env vs tys' pairs)
    case groupRes of
        Left err -> pure (groupFails env vs tys' groupName gKey mKey err)
        Right (_, groupTy, groupE) ->
            let
                -- The member types are closed. The body of member j is in
                -- the scope below its value, where the value of the group
                -- row is entry 2j + 1.
                projAt j = groupProj (2 * j + 1) tys' j
                members = zip3 [0 ..] vs tys'
                rows = [(mKey v, Binding (getOccString v) (Right ty) (Right (projAt j)) True) | (j, v, ty) <- members]
                pushMember acc (j, v, ty) = BTransparent (Just (idName v)) ty (projAt j) : BVar v : acc
                env' = foldl pushMember (BTransparent Nothing groupTy groupE : BAnon : env) members
             in
                pure ((gKey, Binding groupName (Right groupTy) (Right groupE) True) : rows, env')

{- | The rows of a group that fails: the group row takes no entry, and member
@j@ is an assumed row @j@ entries after the scope of the member types.
-}
groupFails ::
    [Bnd] ->
    [Id] ->
    [Ty] ->
    String ->
    GlobalKey ->
    (Id -> GlobalKey) ->
    String ->
    ([(GlobalKey, Binding)], [Bnd])
groupFails env vs tys' groupName gKey mKey err =
    let here = [(mKey v, Binding (getOccString v) (Right (shiftTyN j ty)) (Left ("member of the group " ++ groupName)) False) | (j, (v, ty)) <- zip [0 ..] (zip vs tys')]
        env' = foldl (\acc v -> BVar v : acc) env vs
     in ((gKey, Binding groupName (Left err) (Left err) False) : here, env')

-- | Translate a mutually recursive group whose members stay verified rows.
importOpaqueGroup ::
    [Bnd] ->
    [(Id, Core.CoreExpr)] ->
    [Ty] ->
    Bool ->
    String ->
    GlobalKey ->
    (Id -> GlobalKey) ->
    M ([(GlobalKey, Binding)], [Bnd])
importOpaqueGroup env pairs tys' closed groupName gKey mKey =
    let vs = map fst pairs
     in do
            groupRes <- tryM (if closed then buildLocalGroup env vs tys' pairs else buildOpenGroup env vs tys' pairs)
            case groupRes of
                Left err -> pure (groupFails env vs tys' groupName gKey mKey err)
                Right (d, typeDeps, sgParamTys, groupTy, groupE, closedTable) -> do
                    tysFinal <- either (const tys') id <$> tryM (mapM (trTy env . idType) vs)
                    let membersFinal = zip vs tysFinal
                    projs <- forM (zip [0 ..] membersFinal) $ \(j, (v, ty)) -> do
                        -- The row of member j is j + 1 entries after the scope of
                        -- the member types. Only open types change. See Note
                        -- [Groups over slots].
                        let atRow t = if closed then t else shiftTyN (j + 1) t
                        projE <-
                            if null typeDeps
                                then pure (groupProj j (map atRow tysFinal) j)
                                else either (const (groupProj j tysFinal j)) id <$> tryM (buildSharedGroupProj env d typeDeps sgParamTys j)
                        pure (mKey v, Binding (getOccString v) (Right (atRow ty)) (Right projE) False)
                    -- A member of an open group does not unfold. See Note [Groups over slots].
                    let pushMember acc (j, (v, _))
                            | closed = pushGroupMember v d membersFinal pairs j closedTable acc
                            | otherwise = BVar v : acc
                        env' = foldl pushMember (BAnon : env) (zip [0 ..] membersFinal)
                    pure ((gKey, Binding groupName (Right groupTy) (Right groupE) False) : projs, env')

{- | Translate a closed local mutually recursive group, sharing closed helper tables
and registering closed source-table groups in 'stSharedDefs' for later bindings.
-}
buildLocalGroup :: [Bnd] -> [Id] -> [Ty] -> [(Id, Core.CoreExpr)] -> M (Int, [SharedDef], [Ty], Ty, Expr, Maybe Expr)
buildLocalGroup _ [] _ _ = failM "empty local recursive group"
buildLocalGroup env vs@(firstId : _) tys' pairs = do
    unless (all (isLiftedTypeKind . typeKind . idType) vs) $ failM "unlifted field in a recursive group tuple"
    let selfSet = Set.fromList (map idName vs)
        filt = filter (\v -> not (idName v `Set.member` selfSet))
    typeCandIds <- collectHelperIds env (map idType vs) []
    bodyCandIds <- collectHelperIds env [] (map snd pairs)
    typeDepMbs <- mapM (fmap (either (const Nothing) id) . tryM . ensureShared env) (filt typeCandIds)
    bodyDepMbs <- mapM (fmap (either (const Nothing) id) . tryM . ensureShared env) (filt bodyCandIds)
    st1 <- M (\s -> Right (s, s))
    blocked <- sigBlockedFuns env (concatMap (nonDetEltsUniqSet . tyConsOfType . idType) vs ++ concatMap (exprTyCons . snd) pairs)
    let alreadyBound nm = any (\case BVar w -> idName w == nm; BGroup _ ms -> any ((== nm) . idName . fst) ms; _ -> False) env
        usableLocalDep k = do
            sd <- usableCanonDep st1 blocked k
            guard (not (alreadyBound (canonSharedKey sd)) && not (alreadyBound (sdKey sd)))
            Just sd
        typeDeps = [sd | k <- expandRecKeys (stSharedDefs st1) [sdKey sd | Just sd <- typeDepMbs], Just sd <- [usableLocalDep k]]
        typeDepSet = Set.fromList (map sdKey typeDeps)
        bodyDeps =
            [ sd
            | k <- expandRecKeys (stSharedDefs st1) [sdKey sd | Just sd <- bodyDepMbs]
            , not (k `Set.member` typeDepSet)
            , Just sd <- [usableLocalDep k]
            ]
        bodyDepKeys = map sdKey bodyDeps
        hasSourceTable = any (isJust . sourceTableId_maybe) vs
        hasBodyAxioms = not (null (concatMap (exprCoRuleTyCons . snd) pairs))
        members = zip vs tys'
        tags = map (const TagTm) tys'
        registerGroup d depKeys openMethods closedTuple = do
            let key = idName firstId
                sg = SharedGroup key d [] depKeys vs tys' openMethods
                tupleDef = SharedDef key firstId (TCon (nat d)) depKeys closedTuple (SKGroupTuple sg)
                memberDefs =
                    [ ( idName v
                      , SharedDef (idName v) v t [key] (projectGroup closedTuple tys' j) (SKGroupMember sg j)
                      )
                    | (j, (v, t)) <- zip [0 ..] members
                    ]
            M $ \s ->
                Right
                    ( ()
                    , s
                        { stSharedDefs = Map.union (Map.fromList memberDefs) (stSharedDefs s)
                        , stSharedGroups = Map.insert key tupleDef (stSharedGroups s)
                        }
                    )
    let localDefEnv = [b | b <- env, case b of BDef{} -> True; BDefGroup _ _ _ _ _ (Just _) -> True; _ -> False]
    if not (null typeDeps) || (hasBodyAxioms && not (null bodyDeps))
        then do
            -- Proof or type-dependent group: parameterize synthetic tuple over typeDeps and wrap once.
            let p = length typeDeps
                typeEnv = reverse (map sharedBndClosed typeDeps) ++ localDefEnv
            sgParamTys <- mapM (trTy typeEnv . idType) vs
            unless (all (isScopedTy p) sgParamTys) $
                failM "open parameterized type in a local recursive group"
            curMod <- M (\s -> Right (stModuleName s, s))
            let grpKey = DKGroup curMod (sort (map getOccString vs))
            d <- allocDeclWithKey grpKey (MkDecl [KTy (sdTy td) | td <- typeDeps] [MkCon (mkFieldSlots sgParamTys)])
            let groupTy = tConApp (nat d) [TTm (sdClosed td) | td <- typeDeps]
            wrapped <- withSharedGroupWrapper env d typeDeps sgParamTys vs pairs
            let closedTable = case I.elaborateE Zero Zero wrapped of
                    Just _ -> Just wrapped
                    Nothing -> Nothing
            pure (d, typeDeps, sgParamTys, groupTy, wrapped, closedTable)
        else
            if hasSourceTable && not (null bodyDeps)
                then do
                    -- Computational source-table group with closed helper deps: build curried method-split SharedGroup.
                    curMod <- M (\s -> Right (stModuleName s, s))
                    let grpKey = DKGroup curMod (sort (map getOccString vs))
                    d <- allocDeclWithKey grpKey (MkDecl [] [MkCon (map (SField TMultMany) tys')])
                    let groupTy = TCon (nat d)
                        depEnv = reverse (map sharedBndClosed bodyDeps) ++ localDefEnv
                        depTys = map sdTy bodyDeps
                        (_, mkGroup) = mkGroupCombinator d tys' depTys
                    openRes <- tryM $ do
                        openMethods <- mapM (trOpenGroupMethod groupTy vs tys' depTys depEnv . snd) pairs
                        let closedTuple = foldl EApp (foldl EApp mkGroup (map fst openMethods)) (map sdClosed bodyDeps)
                        unless (reflect closedTuple == TTm closedTuple && isJust (I.elaborateE Zero Zero closedTuple)) $
                            failM "open local source-table group"
                        pure (openMethods, closedTuple)
                    case openRes of
                        Right (openMethods, closedTuple) -> do
                            registerGroup d bodyDepKeys openMethods closedTuple
                            pure (d, [], tys', groupTy, closedTuple, Just closedTuple)
                        Left _ -> do
                            rhss <- zipWithM (sharedLocalMethod (BGroup d members : env)) tys' pairs
                            let groupE = EFix groupTy (ECon (nat d) 0 [] tags [] [] rhss)
                                closedTable = case I.elaborateE Zero Zero groupE of
                                    Just _ -> Just groupE
                                    Nothing -> Nothing
                            pure (d, [], tys', groupTy, groupE, closedTable)
                else do
                    -- Ordinary local recursive group (preserves EFix shape for closed local tables).
                    (d, groupTy, groupE) <- buildPlainGroup env vs tys' pairs
                    let closedTable = case I.elaborateE Zero Zero groupE of
                            Just _ -> Just groupE
                            Nothing -> Nothing
                    -- If closed and has a source table with >=3 members or a large case split, register the method-split SharedGroup.
                    let hasLargeCase (Core.Case _ _ _ alts) = length alts >= 4 || any (\(Core.Alt _ _ e) -> hasLargeCase e) alts
                        hasLargeCase (Core.Lam _ e) = hasLargeCase e
                        hasLargeCase (Core.App f a) = hasLargeCase f || hasLargeCase a
                        hasLargeCase (Core.Let b e) = hasLargeCase e || any (hasLargeCase . snd) (Core.flattenBinds [b])
                        hasLargeCase (Core.Cast e _) = hasLargeCase e
                        hasLargeCase (Core.Tick _ e) = hasLargeCase e
                        hasLargeCase _ = False
                    if hasSourceTable && isJust closedTable && (length vs >= 3 || any (hasLargeCase . snd) pairs)
                        then do
                            openRes <- tryM (mapM (trOpenGroupMethod groupTy vs tys' [] localDefEnv . snd) pairs)
                            case openRes of
                                Right openMethods -> do
                                    let (_, mkGroup) = mkGroupCombinator d tys' []
                                        closedTuple = foldl EApp mkGroup (map fst openMethods)
                                    if reflect closedTuple == TTm closedTuple && isJust (I.elaborateE Zero Zero closedTuple)
                                        then do
                                            registerGroup d [] openMethods closedTuple
                                            pure (d, [], tys', groupTy, closedTuple, Just closedTuple)
                                        else pure (d, [], tys', groupTy, groupE, closedTable)
                                Left _ -> pure (d, [], tys', groupTy, groupE, closedTable)
                        else pure (d, [], tys', groupTy, groupE, closedTable)

{- | The fixed point of a closed local group: a new declaration with one
constructor, which has a field for each member. Preserves sharing of both
local 'BDefGroup's and external (non-@--dep@) 'SKGroupTuple's once per
referenced group in each method (see Note [Transparent groups]).
-}
buildPlainGroup :: [Bnd] -> [Id] -> [Ty] -> [(Id, Core.CoreExpr)] -> M (Int, Ty, Expr)
buildPlainGroup env vs tys' pairs = do
    unless (all (isLiftedTypeKind . typeKind . idType) vs) $ failM "unlifted field in a recursive group tuple"
    curMod <- M (\s -> Right (stModuleName s, s))
    let grpKey = DKGroup curMod (sort (map getOccString vs))
    d <- allocDeclWithKey grpKey (MkDecl [] [MkCon (map (SField TMultMany) tys')])
    let groupTy = TCon (nat d)
        members = zip vs tys'
        selfSet = Set.fromList (map idName vs)
        filt = filter (\v -> not (idName v `Set.member` selfSet))
    bodyCandIds <- collectHelperIds env [] (map snd pairs)
    bodyDepMbs <- mapM (fmap (either (const Nothing) id) . tryM . ensureShared env) (filt bodyCandIds)
    st1 <- M (\s -> Right (s, s))
    blocked <- sigBlockedFuns env (concatMap (nonDetEltsUniqSet . tyConsOfType . idType) vs ++ concatMap (exprTyCons . snd) pairs)
    let alreadyBound nm = any (\case BVar w -> idName w == nm; BGroup _ ms -> any ((== nm) . idName . fst) ms; _ -> False) env
        usableExtGroup k = do
            sd <- usableCanonDep st1 blocked k
            guard (not (alreadyBound (canonSharedKey sd)) && not (alreadyBound (sdKey sd)))
            case sdKind sd of
                SKGroupTuple sg | null (sgTypeDeps sg) -> Just (sgDecl sg, zip (sgIds sg) (sgParamTys sg), sdClosed sd)
                _ -> Nothing
        extGroupDeps =
            [ dep
            | k <- expandRecKeys (stSharedDefs st1) [sdKey sd | Just sd <- bodyDepMbs]
            , Just dep <- [usableExtGroup k]
            ]
        sharedPlainMethod baseEnv declared method@(_, rhs) = do
            rhsCandIds <- if null extGroupDeps then pure [] else collectHelperIds env [] [rhs]
            let names = Set.union (Set.fromList (exprAllVarNames rhs)) (Set.fromList (map idName rhsCandIds))
                axiomTcs = Set.fromList (map tyConName (exprCoRuleTyCons rhs))
                localDeps =
                    Map.fromList
                        [ (ld, (ld, lms, table))
                        | BDefGroup f ld lms _ _ (Just table) <- baseEnv
                        , idName f `Set.member` names
                        ]
                extDeps =
                    Map.fromList
                        [ (ed, dep)
                        | dep@(ed, ems, _) <- extGroupDeps
                        , any (\(v, _) -> idName v `Set.member` names) ems
                        , not (any (\(v, _) -> maybe False ((`Set.member` axiomTcs) . tyConName) (sourceTableId_maybe v)) ems)
                        ]
            bindTables (Map.elems (Map.union localDeps extDeps)) baseEnv declared method
    rhss <- zipWithM (sharedPlainMethod (BGroup d members : env)) tys' pairs
    pure (d, groupTy, EFix groupTy (ECon (nat d) 0 [] (map (const TagTm) tys') [] [] rhss))

{- Note [Groups over slots]
~~~~~~~~~~~~~~~~~~~~~~~~~~
The members of a mutually recursive group are the fields of one constructor
of a new declaration. A declaration of the signature is closed. If the
member types mention a value slot, for example the slot of a transparent row
of a @--dep@ module (Note [Transparent source-table rows]), then the member
types are open.

'buildOpenGroup' gives the declaration one parameter for each such slot.
'openSlots' finds the slots in the translated member types: each free de
Bruijn index must be a 'BVar'. Then it adds the slots that the types of these
slots mention. The translated types are the source of the slots, because a
type can mention a slot through the copy of a pinned function. The
parameters are in the order of the scope, outermost first, so that each
parameter kind mentions only the parameters before it. 'strengthenTy'
removes the other entries of the scope from each parameter kind and each
member type. The type of the group applies the declaration to the slots.

The importer checks that the instantiated field types are the member types,
so that the kernel sees the same types in the constructor and in the
projections. A member of an open group is a 'BVar' in later scopes. It does
not unfold, so it does not reduce in a type. A transparent group has closed
member types (Note [Transparent groups]).

If a group fails, each member is an assumed row. The failed group takes no
entry, so the importer shifts the type of member @j@ by @j@.
-}

{- | The value slots that translated types mention, and the slots that the types
of these slots mention, outermost first. Each slot comes with its type in the
scope of the environment. See Note [Groups over slots].
-}
openSlots :: [Bnd] -> [Ty] -> M [(Int, Ty)]
openSlots env = go Map.empty
  where
    go acc [] = pure (Map.toDescList acc)
    go acc (t : ts) = do
        new <- forM [i | i <- freeIndices env t, not (Map.member i acc)] $ \i -> case env !! i of
            BVar v -> (\st -> (i, shiftTyN (i + 1) st)) <$> trTy (drop (i + 1) env) (idType v)
            BUpSlot _ _ st -> pure (i, shiftTyN (i + 1) st)
            _ -> failM "an open member type of a recursive group refers to an entry that is not a value"
        go (Map.union acc (Map.fromList new)) (map snd new ++ ts)

-- | The de Bruijn indices of the entries of the environment that a type mentions.
freeIndices :: [Bnd] -> Ty -> [Int]
freeIndices env t = [i | i <- [0 .. length env - 1], not (freshFlagTy (nat i) t)]

{- | Remove from a type each entry of the environment that is not in the kept
set. The kept entries become the innermost variables, in the same order. See
Note [Groups over slots].
-}
strengthenTy :: [Bnd] -> Set.Set Int -> Ty -> M Ty
strengthenTy env keep t = foldM drop1 t [c | c <- [length env - 1, length env - 2 .. 0], not (Set.member c keep)]
  where
    drop1 acc c
        | freshFlagTy (nat c) acc = pure (substTy (nat c) (typeRepl unmatchableTy) acc)
        | otherwise = failM "strengthenTy: the type mentions a removed entry"

{- | Translate a local mutually recursive group whose member types mention value
slots. The declaration of the group takes a parameter for each slot. See Note
[Groups over slots].
-}
buildOpenGroup :: [Bnd] -> [Id] -> [Ty] -> [(Id, Core.CoreExpr)] -> M (Int, [SharedDef], [Ty], Ty, Expr, Maybe Expr)
buildOpenGroup env vs tys' pairs = do
    unless (all (isLiftedTypeKind . typeKind . idType) vs) $ failM "unlifted field in a recursive group tuple"
    slots <- openSlots env tys'
    let keep = Set.fromList (map fst slots)
    kinds <- forM (zip [0 ..] slots) $ \(j, (_, t)) -> KTy <$> strengthenTy env (Set.fromList (map fst (take j slots))) t
    paramTys <- mapM (strengthenTy env keep) tys'
    let args = [reflect (EVar (nat i)) | (i, _) <- slots]
    unless (map (substParams (revTys args)) paramTys == tys') $ failM "the member types of a local recursive group differ from its declaration"
    curMod <- M (\s -> Right (stModuleName s, s))
    let grpKey = DKGroup curMod (sort (map getOccString vs))
    d <- allocDeclWithKey grpKey (MkDecl kinds [MkCon (mkFieldSlots paramTys)])
    let groupTy = tConApp (nat d) args
    rhss <- zipWithM (sharedLocalMethod (BGroup d (zip vs tys') : env)) tys' pairs
    let groupE = EFix groupTy (ECon (nat d) 0 (map (shiftTyN 1) args) (map (const TagTm) tys') [] [] rhss)
    pure (d, [], tys', groupTy, groupE, Nothing)

{- Note [Transparent source-table rows]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A source-table function can occur in the types of later bindings, also in
other modules. The kernel gives a transparent definition two context entries
('DefTransparent' in "DHCore.Dep.Env"): the retained value, and above it the
equation between the value and its body.

The importer makes a top-level source-table function a transparent row
('bindingTransparent') when its type and its body are in the subset and the
function is not pinned (see below). "DHCoreHost.CheckedEnv" checks the row
with 'extendTransparentIn', and the exporter writes it as an 'OhsTransparent'
row. If the kernel rejects the row, "DHCoreHost.CheckedEnv" still adds two
entries (Note [Rejected transparent rows] there), so that the indices of the
later bindings stay correct.

Slots. 'push' binds the value as a 'BVar' and the equation as a
'BTransparent'. A later binding refers to the value slot, in its terms and in
its types. The translator does not translate the Core definition again.
'pushUpstream' binds a transparent row of a @--dep@ module in the same way, so
the types of the two modules agree.

A nonrecursive row with a translatable type and an unsupported body
introduces only its value slot. Terms and types refer to the same opaque
slot. A reduction still needs a checked equation. Recursive definitions and
successfully translated pinned rows continue to copy the Core body.

Reductions. 'unfoldSharedAxiom' proves a source-table reduction with the
equation ('findTransparent'). It replaces the value by the body. If the body
is an 'EFix', it unrolls the body once, and each recursive call refers to the
value slot again. A 'CoStep' holds both ends of a step, so the coercion of
each reduction contains the body.

Pinned functions. The translator must not use a function as a slot in one
place and as a copy in another. Two parts of the translator still need copies:
  * A declaration whose constructors or equations reduce a local source-table
    function via an axiom coercion ('typeCoRuleTyCons', Open Point 2a fast
    path) copies that function because 'MkDecl' has no coercion parameter yet.
    Ordinary declaration mentions of value slots do not pin: they become
    leading 'KTy' parameters (Note [Form A declarations over slots]).
  * A mutually recursive group with a member without a source table is not
    a transparent group (Note [Transparent groups]). Its members are copies,
    and a recursive function that uses it gets a body inside a sharing
    wrapper ('withSharedWrapper'). 'unfoldSharedAxiom' can only unroll an
    'EFix' body.
Thus 'pinnedSourceDefs' keeps a local source-table function as a 'BDef' (a
verified row, copied at each use) when its reference component has a function
reduced by a coercion inside a declaration ('declCoRoots'), or a member of a
group that is not transparent. The component links the references in both
directions. The rule is static, because 'push' binds the dependencies of a
function before the function. A transparent group is not a root.

A function that uses a recursive function of another module also gets a body
inside a sharing wrapper. It stays transparent. If it is recursive, a binding
that needs a reduction of it is outside the subset.

The pins apply only to the functions of the module. If the member types of a
group mention a transparent row of a @--dep@ module, the types are open. See
Note [Groups over slots].
-}

-- | Whether a translated binding is a transparent row. See Note [Transparent source-table rows].
isTransparentRow :: Var -> Either String Ty -> Either String Expr -> M Bool
isTransparentRow v (Right _) (Right _)
    | isJust (sourceTableId_maybe v) = M (\st -> Right (not (idName v `Set.member` stPinnedDefs st), st))
isTransparentRow _ _ _ = pure False

-- A binder enters the scope of later bindings only when its type is in
-- the subset, so that the kernel context has a type for each entry. A
-- transparent row binds its value and its equation. See Note [Transparent
-- source-table rows].
push :: Var -> Core.CoreExpr -> Bool -> Either String Ty -> Either String Expr -> Bool -> [Bnd] -> [Bnd]
push v rhs isRec (Right ty) exprRes transparent env
    | Just _ <- sourceTableId_maybe v = case exprRes of
        Right e | transparent -> BTransparent (Just (idName v)) ty e : BVar v : env
        Left _ | not isRec -> BVar v : env
        _ -> BDef v rhs isRec : env
    | otherwise = BVar v : env
push _ _ _ (Left _) _ _ env = env

pushNoDef :: Var -> Either String Ty -> [Bnd] -> [Bnd]
pushNoDef v (Right _) env = BVar v : env
pushNoDef _ (Left _) env = env

pushGroupMember :: Id -> Int -> [(Id, Ty)] -> [(Id, Core.CoreExpr)] -> Int -> Maybe Expr -> [Bnd] -> [Bnd]
pushGroupMember v d members pairs j closedTable env
    | Just _ <- sourceTableId_maybe v = BDefGroup v d members pairs j closedTable : env
    | otherwise = BVar v : env

-- | The signature so far. See Note [Axioms as reductions].
currentSig :: M Sig
currentSig = M (\s -> Right (Map.elems (stDecls s), s))

-- | The most steps that 'joinTys' takes from each side.
fuel :: Int
fuel = 1000

{- | One step of a type at the first position that steps: the expression of
a 'TTm', under the congruences of datatypes, curried applications, and
promoted constructors.
-}
stepTy :: Sig -> Ty -> Maybe (Co, Ty)
stepTy sig t = case t of
    TTm e -> do
        e' <- stepExpr sig e
        pure (CoStep e e', reflect e')
    TApp f a -> case tConSpine t of
        IsConSpine d ts -> do
            (cos, ts') <- stepArgs ts
            pure (CoCon d cos, tConApp d ts')
        _ -> case stepTy sig f of
            Just (c, f') -> Just (CoApp c (CoRefl a), TApp f' a)
            Nothing -> do
                (c, a') <- stepTy sig a
                pure (CoApp (CoRefl f) c, TApp f a')
    TPro d i ts fs -> do
        (cos, fs') <- stepArgs fs
        pure (CoPro d i ts cos, TPro d i ts fs')
    _ -> Nothing
  where
    stepArgs [] = Nothing
    stepArgs (u : us) = case stepTy sig u of
        Just (c, u') -> Just (c : map CoRefl us, u' : us)
        Nothing -> do
            (cs, us') <- stepArgs us
            pure (CoRefl u : cs, u : us')

{- | If two deterministic reduction paths meet, their remaining steps agree.
Distinct normal forms therefore exclude a common reduct. When either path
reaches the search bound, retain the original bounded join search.
-}
separateNormalForms :: Sig -> Ty -> Ty -> Bool
separateNormalForms sig a b = case (normal fuel a, normal fuel b) of
    (Just x, Just y) -> x /= y
    _ -> False
  where
    normal n t = case stepTy sig t of
        Nothing -> Just t
        Just (_, u) | n > 0 -> normal (n - 1) u
        _ -> Nothing

-- | The types that a type reaches, with a coercion from it to each.
reducts :: Sig -> Ty -> [(Ty, Co)]
reducts sig t0 = (t0, CoRefl t0) : go fuel t0 Nothing
  where
    go n t c = case stepTy sig t of
        Just (c1, t1)
            | n > 0 ->
                let c' = maybe c1 (`CoTrans` c1) c
                 in (t1, c') : go (n - 1 :: Int) t1 (Just c')
        _ -> []

{- | A coercion between two types from a common reduct. See Note [Axioms as
reductions].
-}
joinTys :: Sig -> Ty -> Ty -> Maybe Co
joinTys sig t1 t2 =
    let rs2 = reducts sig t2
     in case [(c1, c2) | (u, c1) <- reducts sig t1, Just c2 <- [lookup u rs2]] of
            (c1, c2) : _
                | c2 == CoRefl t2 -> Just c1
                | c1 == CoRefl t1 -> Just (CoSym c2)
                | otherwise -> Just (CoTrans c1 (CoSym c2))
            [] -> Nothing
