{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone logical sub-judgment over 'DHCore.Dep.Syntax' for Slice 10a-1.

See Note [Standalone logical sub-judgment without System DE] and
Note [Universe stratification and Godel's incompleteness boundary].
-}
module DHCore.Dep.Logical.Typing (
    -- * Predicative universe levels
    Level (..),

    -- * Well-formed logical signatures and contexts
    LogicalWfSig (..),
    mkLogicalWfSig (..),
    logicalToWfSig (..),
    logicalToLogicalSig (..),
    LogicalWfCtx (..),

    -- * Stratified logical kinding
    logicalDecl (..),
    LogicalWfIdxKind (..),
    LogicalKind (..),
    LogicalKArgs (..),
    LogicalRuntimeType (..),

    -- * Standalone logical typing
    LogicalLitBranches (..),
    LogicalSlotsOk (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalHasType (..),
    FieldKinds (..),
    LogicalBranch (..),

    -- * Embedding theorems into the full Dependent Core kernel
    logicalIdxToWfKind (..),
    logicalKArgsToKArgs (..),
    logicalToHasKind (..),
    logicalToRuntimeType (..),
    logicalToLitBranches (..),
    logicalToSlotsOk (..),
    logicalToAltsOk (..),
    logicalToAltsROk (..),
    logicalToHasType (..),
) where

import DHCore.Dep.Fresh (FreshTy, LetIndexOk)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, DataPremises, FixAltsShape, dataFix (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), NatDecl, RetSuccCtx, RetZeroCtx, arrsTy (..), lamsLen (..), natFixN (..), natFixR (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Meta (kArgsToKind)
import DHCore.Dep.Prim (PrimLit, litType (..), primRep (..))
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles, inferLeastRoles)
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Is (..),
    Lookup (..),
    RoleTable,
    Sig,
    Slot (..),
    declParams (..),
    galtTy (..),
    lookupAlgInd (..),
    lookupVal (..),
    rigidDecl (..),
    slotOrder (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    Ty (..),
    altTy (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    revTys (..),
    shiftTy (..),
    shiftTyN (..),
    substParamsD (..),
    substParamsKind (..),
    substParamsKindD (..),
    tConApp (..),
    tyArgs (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Apart,
    CoHas,
    Entry (..),
    FieldMultsOk,
    HasKind (..),
    HasType (..),
    KArgs (..),
    LitBranches (..),
    LookupEntry,
    RCoHas,
    RuntimeType (..),
    SlotMultsOk,
    SlotsOk (..),
    WfKind (..),
    WfSig,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Standalone logical sub-judgment without System DE]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module defines the Slice 10a-1 standalone logical sub-judgment over the
existing 'DHCore.Dep.Syntax' types and expressions:

  * It introduces zero changes to 'DHCore.Dep.Syntax', 'DHCore.Dep.Typing',
    'DHCore.Dep.Step', 'DHCore.Dep.Preserve', 'DHCore.Dep.Check', or the
    GHC Core importer.
  * It does not depend on GHC's @system-de@ branch or on @%L@/@%P@ Core
    termination modalities.
  * Every derivation of 'LogicalHasType' embeds directly into the full kernel
    judgment 'HasType' via 'logicalToHasType'.

Slice 10a-1 excludes 'EFix', non-positive datatypes, recursive newtypes,
impredicative type quantification, higher-kinded quantification, erased
existentials ('TExists'/'EPack'/'EUnpack*'), and type families ('TFam').
Slice 15 (D1) admits one form of 'EFix': the recursor-shaped fixed point
over Peano data of 'LTyFixNat'.
Slice 10a-2 adds a standalone AVW17 sized-types model (Abel, Vezzosi, and
Winterhalter, ICFP 2017) under "DHCore.Dep.Sized" (an orthogonal sibling of
"DHCore.Dep.Logical") for sized inductive
recursion and coinductive corecursion without modifying core syntax.
Connecting GHC's @%L@/@%P@ annotations and wired-in @GHC.Size@ primitives to
Slice 10a stays in Slice 10b on a separate branch until @system-de@ and
@sized-types@ land in GHC.
-}

{- Note [Universe stratification and Godel's incompleteness boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An impredicative @Type :: Type@ universe is logically inconsistent even
without 'EFix' or negative datatypes, by Hurkens' simplification of Girard's
paradox (Hurkens, TLCA 1995). Even while 'DHCore.Dep.Syntax' keeps 'KType'
as a kind rather than a type (see PLAN.md Slice 11e), impredicative
quantification at 'TAll _ KType' still requires a metatheory strictly stronger
than the object language. By Godel's second incompleteness theorem (GOALS.md),
a total, strictly positive metatheory proves normalization and consistency for
predicative universe levels strictly below its own strength without relying on
Haskell's @Type :: Type@ loophole.

Slice 10a-1 therefore stratifies logical types into two invisible predicative
levels ('Level'):

  * 'L0' (small types): 'TMatchability', 'TPrim', 'TArr', 'TPi', index
    quantification @TAll mf (KTy a)@, coercion arrows 'TCoArr'/'TCoArrR',
    strictly positive algebraic datatypes and GADTs ('MkDecl'), and strictly
    acyclic newtypes ('MkNewDecl').
  * 'L1' (predicative Rank-1 polymorphism): 'L0' types plus @TAll mf KType b@
    quantifying over 'L0' types, with arbitrary right-nesting of 'TAll KType',
    'TAll (KTy _)', 'TArr', 'TPi', 'TCoArr', and 'TCoArrR' over 'L0' domains.
    'LTyLet' allows binding 'L1' values (Hindley-Milner style @let@
    polymorphism) while function domains remain 'L0'.

In "DHCore.Dep.Logical.NbE", 'Red0' interprets 'L0' over type shapes
('SkelTy') and strictly positive 'MuData' fixpoints, and 'Red1' is a strictly
positive GADT layered strictly above 'Red0'. Neither layer invokes @Type ::
Type@ circularly.

This same design guides GHC's planned @logical-types@ branch: invisible
predicative universe stratification (generalizing 'L0'/'L1' to inferred finite
levels) applies strictly inside @logical-types@ / @%L@, closing @Type :: Type@
(Hurkens 1995) inside the logical fragment while leaving @Type :: Type@ and
ordinary Haskell syntax unchanged in programmatic (@%P@) code.

Primary references:
  * Richard A. Eisenberg, Dependent Types in Haskell: Theory and Practice,
    PhD thesis, University of Pennsylvania, 2016 (Pico).
  * Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A.
    Eisenberg, "A Role for Dependent Types in Haskell", ICFP 2019 (System DR).
  * Andreas Abel, Andrea Vezzosi, and Théo Winterhalter, "Normalization by
    Evaluation for Sized Dependent Types", ICFP 2017 (AVW17).
  * Yiyun Liu and Stephanie Weirich, "Dependently-Typed Programming with
    Logical Equality Reflection", ICFP 2023 (System DE).
  * Antonius J. C. Hurkens, "A Simplification of Girard's Paradox",
    TLCA 1995 (Hurkens' paradox).
-}

-- | Predicative universe level of the Slice 10a-1 logical fragment.
data Level
    = -- | Small types: monomorphic, dependent, index-polymorphic, GADTs, acyclic newtypes.
      L0
    | -- | Predicative Rank-1 polymorphism quantifying over 'L0' types.
      L1
    deriving (Eq, Show)

{- | A signature that is well formed for the full kernel ('WfSig'), strictly
positive and acyclic-newtype guarded ('LogicalSig'), and paired with its
inferred least sound role table ('LeastRoles').
-}
type LogicalWfSig :: Sig -> Type
data LogicalWfSig sig where
    MkLogicalWfSig ::
        foreach (rt :: RoleTable) ->
        WfSig sig ->
        LogicalSig sig ->
        LeastRoles sig rt ->
        LogicalWfSig sig

-- | Construct a 'LogicalWfSig' by inferring the least sound role table.
mkLogicalWfSig ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    LogicalSig sig ->
    LogicalWfSig sig
mkLogicalWfSig sig ws ls = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> MkLogicalWfSig rt ws ls lr

-- | Forget strict positivity to recover the kernel 'WfSig'.
logicalToWfSig :: LogicalWfSig sig -> WfSig sig
logicalToWfSig (MkLogicalWfSig _ ws _ _) = ws

-- | Extract the 'LogicalSig' strict positivity witness.
logicalToLogicalSig :: LogicalWfSig sig -> LogicalSig sig
logicalToLogicalSig (MkLogicalWfSig _ _ ls _) = ls

-- | Well-formedness of an index kind @KTy a@ in the Slice 10a-1 fragment.
type LogicalWfIdxKind :: Sig -> List Entry -> Kind -> Type
data LogicalWfIdxKind sig g k where
    LWIKPrim :: LogicalWfIdxKind sig g (KTy (TPrim p))
    LWIKTy :: LogicalKind sig g L0 a KType -> LogicalWfIdxKind sig g (KTy a)

-- | True for inductive datatypes and newtypes allowed in the Slice 10a logical fragment.
logicalDecl :: Decl -> Bool
logicalDecl (MkDecl _ _) = True
logicalDecl (MkNewDecl _ _) = True
logicalDecl (MkCoDecl _ _) = False
logicalDecl (MkFamilyDecl _ _ _) = False

-- | Stratified logical kinding judgment. See Note [Universe stratification and Godel's incompleteness boundary].
type LogicalKind :: Sig -> List Entry -> Level -> Ty -> Kind -> Type
data LogicalKind sig g lvl t k where
    LKVarT :: LookupEntry g x (EType KType) -> LogicalKind sig g L0 (TVar x) KType
    LKMatchability :: LogicalKind sig g L0 TMatchability KType
    LKMultiplicity :: LogicalKind sig g L0 TMultiplicity KType
    LKPrim :: LogicalKind sig g L0 (TPrim p) (KUnboxed (primRep p))
    LKArrPrim ::
        HasKind sig g mf (KTy TMatchability) ->
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig g L0 (TArr tm mf mp a (TPrim p)) KType
    LKArr ::
        HasKind sig g mf (KTy TMatchability) ->
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig g lvl b KType ->
        LogicalKind sig g lvl (TArr tm mf mp a b) KType
    LKPi ::
        mkRetFun tm vis mp a b :~: TPi tm vis mp a b ->
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) lvl b KType ->
        LogicalKind sig g lvl (TPi tm vis mp a b) KType
    LKAllIdx ::
        HasKind sig g mf (KTy TMatchability) ->
        LogicalWfIdxKind sig g k ->
        LogicalKind sig (EType k : g) lvl b KType ->
        LogicalKind sig g lvl (TAll tm mf k b) KType
    LKAllType ::
        HasKind sig g mf (KTy TMatchability) ->
        LogicalKind sig (EType KType : g) L1 b KType ->
        LogicalKind sig g L1 (TAll tm mf KType b) KType
    LKCoArr ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        LogicalKind sig (ECoer t1 t2 : g) lvl b KType ->
        LogicalKind sig g lvl (TCoArr t1 t2 b) KType
    LKCoArrR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        LogicalKind sig (ECoerR t1 t2 : g) lvl b KType ->
        LogicalKind sig g lvl (TCoArrR t1 t2 b) KType
    LKConApp ::
        (logicalDecl decl ~ True) =>
        Is d ->
        Is ts ->
        Lookup sig d decl ->
        LogicalKArgs sig g ts (declParams decl) [] ->
        LogicalKind sig g L0 (tConApp d ts) KType
    LK0To1 ::
        LogicalKind sig g L0 t KType ->
        LogicalKind sig g L1 t KType

{- | Arguments of a logical datatype or newtype against its parameter telescope.
Each 'KType' argument must be a small ('L0') type; each @KTy a@ argument uses
the kernel index kinding judgment 'HasKind'.
-}
type LogicalKArgs :: Sig -> List Entry -> List Ty -> List Kind -> List Ty -> Type
data LogicalKArgs sig g ts ks env where
    LKArgsNil :: LogicalKArgs sig g [] [] env
    LKArgsType ::
        LogicalKind sig g L0 t KType ->
        LogicalKArgs sig g ts ks (t : env) ->
        LogicalKArgs sig g (t : ts) (KType : ks) env
    LKArgsIdx ::
        HasKind sig g t (substParamsKind env (KTy a)) ->
        LogicalKArgs sig g ts ks (t : env) ->
        LogicalKArgs sig g (t : ts) (KTy a : ks) env

-- | Runtime result types admitted by strict logical cases.
type LogicalRuntimeType :: Sig -> List Entry -> Level -> Ty -> Type
data LogicalRuntimeType sig g lvl t where
    LLiftedResult :: LogicalKind sig g lvl t KType -> LogicalRuntimeType sig g lvl t
    LPrimitiveResult :: LogicalRuntimeType sig g L0 (TPrim p)

-- | Well-formedness of a context for the logical fragment.
type LogicalWfCtx :: Sig -> List Entry -> Type
data LogicalWfCtx sig g where
    LWCNil :: LogicalWfCtx sig []
    LWCType :: LogicalWfCtx sig g -> LogicalWfCtx sig (EType KType : g)
    LWCTypeIdx ::
        LogicalWfIdxKind sig g k ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (EType k : g)
    LWCTerm ::
        LogicalKind sig g lvl a KType ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ETerm a : g)
    LWCTermPrim ::
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ETerm (TPrim p) : g)
    LWCRet ::
        LogicalKind sig g L0 a KType ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ERet a : g)
    LWCTypeR ::
        LogicalKind sig g L0 a KType ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ETypeR a : g)
    LWCCoer ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ECoer t1 t2 : g)
    LWCCoerR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ECoerR t1 t2 : g)

-- | Literal case branches in the logical fragment.
type LogicalLitBranches :: Sig -> List Entry -> Level -> List PrimLit -> List Expr -> Ty -> Type
data LogicalLitBranches sig g lvl ks es t where
    LLBNil :: LogicalLitBranches sig g lvl [] [] t
    LLBCons ::
        LogicalHasType sig g lvl e t ->
        LogicalLitBranches sig g lvl ks es t ->
        LogicalLitBranches sig g lvl (l : ks) (e : es) t

{- | Constructor arguments checked in telescope order in the logical fragment.
Existential slots are restricted to index kinds @KTy a@ (enforced by
'LogicalSig' as well as here), and fields are typed at level 'L0'.
-}
type LogicalSlotsOk :: Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
data LogicalSlotsOk sig g slots xs kos es env where
    LSlotsNil :: LogicalSlotsOk sig g [] [] [] [] env
    LSlotsExIdx ::
        HasKind sig g x (substParamsKindD Zero env (KTy a)) ->
        LogicalSlotsOk sig g slots xs kos es (ArgTy x : env) ->
        LogicalSlotsOk sig g (SEx (KTy a) : slots) (x : xs) kos es env
    LSlotsEq ::
        CoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env rt) ->
        LogicalSlotsOk sig g slots xs kos es (ArgCo ko : env) ->
        LogicalSlotsOk sig g (SEq (MkEqn l rt) : slots) xs (RANom ko : kos) es env
    LSlotsEqR ::
        RCoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env rt) ->
        LogicalSlotsOk sig g slots xs kos es env ->
        LogicalSlotsOk sig g (SEqR (MkEqn l rt) : slots) xs (RARep ko : kos) es env
    LSlotsPrim ::
        LogicalHasType sig g L0 e (TPrim p) ->
        LogicalSlotsOk sig g slots xs kos es env ->
        LogicalSlotsOk sig g (SPrimField p : slots) xs kos (e : es) env
    LSlotsField ::
        LogicalHasType sig g L0 e (substParamsD Zero env f) ->
        LogicalSlotsOk sig g slots xs kos es (ArgTy (reflect e) : env) ->
        LogicalSlotsOk sig g (SField mp f : slots) xs kos (e : es) env

-- | Alternatives of an ordinary logical match.
type LogicalAltsOk :: Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Type
data LogicalAltsOk sig g q alts cs ts r where
    LAltsNil :: LogicalAltsOk sig g q [] [] ts r
    LAltsCons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        LogicalHasType sig g L0 alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        LogicalAltsOk sig g q alts cs ts r ->
        LogicalAltsOk sig g q (alt : alts) (MkCon slots : cs) ts r

-- | Alternatives of a retained logical match.
type LogicalAltsROk :: Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data LogicalAltsROk sig g q alts cs ts i d j r where
    LAltsRNil :: LogicalAltsROk sig g q [] [] ts i d j r
    LAltsRCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        LogicalHasType sig g L0 alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        LogicalAltsROk sig g q alts cs ts i d (Succ j) r ->
        LogicalAltsROk sig g q (alt : alts) (MkCon slots : cs) ts i d j r

-- | Checked kinds for all source field binder annotations in their scopes.
type FieldKinds :: Sig -> List Entry -> List LamB -> Type
data FieldKinds sig g bs where
    FieldKindsEnd :: FieldKinds sig g []
    FieldKindsCons ::
        LogicalRuntimeType sig g L0 a ->
        FieldKinds sig (ETerm a : g) bs ->
        FieldKinds sig g (MkLamB m mp a : bs)

-- | The logical typing premise of one structural alternative.
newtype LogicalBranch sig g e a = LogicalBranch (LogicalHasType sig g L0 e a)

{- | Standalone logical typing judgment over 'DHCore.Dep.Syntax'.
See Note [Standalone logical sub-judgment without System DE].
-}
type LogicalHasType :: Sig -> List Entry -> Level -> Expr -> Ty -> Type
data LogicalHasType sig g lvl e a where
    LTyVar ::
        LookupEntry g x (ETerm a) ->
        LogicalRuntimeType sig g lvl a ->
        LogicalHasType sig g lvl (EVar x) a
    LTyVarR ::
        LookupEntry g x (ERet a) ->
        LogicalKind sig g L0 a KType ->
        LogicalHasType sig g L0 (EVar x) a
    LTyVarTR ::
        LookupEntry g x (ETypeR a) ->
        LogicalKind sig g L0 a KType ->
        LogicalHasType sig g L0 (EVar x) a
    LTyMatch :: LogicalHasType sig g L0 (EMatch m) TMatchability
    LTyMultOne :: LogicalHasType sig g L0 EMultOne TMultiplicity
    LTyMultMany :: LogicalHasType sig g L0 EMultMany TMultiplicity
    LTyMultMul ::
        LogicalHasType sig g L0 p TMultiplicity ->
        LogicalHasType sig g L0 q TMultiplicity ->
        LogicalHasType sig g L0 (EMultMul p q) TMultiplicity
    LTyLit :: LogicalHasType sig g L0 (ELit l) (TPrim (litType l))
    LTyLam ::
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalHasType sig (ETerm a : g) lvl e b ->
        FreshTy Zero b ->
        LogicalHasType sig g lvl (ELam tm mp a e) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))
    LTyLamR ::
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) lvl b KType ->
        LogicalHasType sig (ERet a : g) lvl e b ->
        LogicalHasType sig g lvl (ELamR tm vis mp a e) (mkRetFun tm vis mp a b)
    LTyApp ::
        LogicalHasType sig g lvl f (TArr tm mf mp a b) ->
        LogicalHasType sig g L0 e a ->
        LogicalHasType sig g lvl (EApp f e) b
    LTyAppR ::
        LogicalHasType sig g lvl f (TPi tm vis mp a b) ->
        LogicalHasType sig g L0 e a ->
        LogicalHasType sig g lvl (EApp f e) (instTm b e)
    LTyTLamIdx ::
        LogicalWfIdxKind sig g k ->
        LogicalKind sig (EType k : g) lvl b KType ->
        LogicalHasType sig (EType k : g) lvl e b ->
        LogicalHasType sig g lvl (ETLam tm k e) (TAll tm (TTm (EMatch Unmatchable)) k b)
    LTyTAppIdx ::
        LogicalHasType sig g lvl e (TAll tm mf (KTy a) b) ->
        HasKind sig g t (KTy a) ->
        LogicalHasType sig g lvl (ETApp e t) (instTy b t)
    LTyTLamType ::
        LogicalKind sig (EType KType : g) L1 b KType ->
        LogicalHasType sig (EType KType : g) L1 e b ->
        LogicalHasType sig g L1 (ETLam tm KType e) (TAll tm (TTm (EMatch Unmatchable)) KType b)
    LTyTAppType ::
        LogicalHasType sig g L1 e (TAll tm mf KType b) ->
        LogicalKind sig g L0 t KType ->
        LogicalHasType sig g L1 (ETApp e t) (instTy b t)
    LTyCoLam ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        LogicalKind sig (ECoer t1 t2 : g) lvl b KType ->
        LogicalHasType sig (ECoer t1 t2 : g) lvl e b ->
        LogicalHasType sig g lvl (ECoLam t1 t2 e) (TCoArr t1 t2 b)
    LTyCoLamR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        LogicalKind sig (ECoerR t1 t2 : g) lvl b KType ->
        LogicalHasType sig (ECoerR t1 t2 : g) lvl e b ->
        LogicalHasType sig g lvl (ECoLamR t1 t2 e) (TCoArrR t1 t2 b)
    LTyCoApp ::
        LogicalHasType sig g lvl f (TCoArr t1 t2 b) ->
        CoHas sig g co t1 t2 ->
        LogicalHasType sig g lvl (ECoApp f co) (instCo b co)
    LTyCoAppR ::
        LogicalHasType sig g lvl f (TCoArrR t1 t2 b) ->
        RCoHas sig g rco t1 t2 ->
        LogicalHasType sig g lvl (ECoAppR f rco) (instRCo b rco)
    LTyCastPrim ::
        LogicalHasType sig g L0 e t ->
        CoHas sig g co t (TPrim p) ->
        LogicalHasType sig g L0 (ECast e co) (TPrim p)
    LTyCast ::
        LogicalHasType sig g L0 e t1 ->
        CoHas sig g co t1 t2 ->
        LogicalKind sig g L0 t2 KType ->
        LogicalHasType sig g L0 (ECast e co) t2
    LTyCastRPrim ::
        LogicalHasType sig g L0 e t ->
        RCoHas sig g rco t (TPrim p) ->
        LogicalHasType sig g L0 (ECastR e rco) (TPrim p)
    LTyCastR ::
        LogicalHasType sig g L0 e t1 ->
        RCoHas sig g rco t1 t2 ->
        LogicalKind sig g L0 t2 KType ->
        LogicalHasType sig g L0 (ECastR e rco) t2
    LTyCon ::
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs i (MkCon slots) ->
        LogicalKArgs sig g ts ks [] ->
        LogicalSlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
        LogicalHasType sig g L0 (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts)
    LTyCaseMatch ::
        LogicalHasType sig g L0 e TMatchability ->
        LogicalRuntimeType sig g lvl r ->
        LogicalHasType sig g lvl m r ->
        LogicalHasType sig g lvl u r ->
        LogicalHasType sig g lvl (ECaseMatch e r m u) r
    LTyCaseLit ::
        LogicalHasType sig g L0 e (TPrim p) ->
        LogicalRuntimeType sig g lvl r ->
        validKeys p ks :~: True ->
        LogicalLitBranches sig (ETerm (TPrim p) : g) lvl ks arms (shiftTy Zero r) ->
        LogicalHasType sig (ETerm (TPrim p) : g) lvl def (shiftTy Zero r) ->
        LogicalHasType sig g lvl (ECaseLit e r ks arms def) r
    LTyCase ::
        HasKind sig g q (KTy TMultiplicity) ->
        LogicalHasType sig g L0 e (tConApp d ts) ->
        Lookup sig d (MkDecl ks cs) ->
        LogicalKArgs sig g ts ks [] ->
        LogicalRuntimeType sig g L0 r ->
        LogicalAltsOk sig g q alts cs ts r ->
        LogicalHasType sig g L0 (ECase q e r alts) r
    LTyCaseR ::
        HasKind sig g q (KTy TMultiplicity) ->
        LogicalHasType sig g L0 e (tConApp d ts) ->
        HasKind sig g i (KTy (tConApp d ts)) ->
        CoHas sig g co i (reflect e) ->
        Lookup sig d (MkDecl ks cs) ->
        LogicalKArgs sig g ts ks [] ->
        LogicalKind sig g L0 r KType ->
        LogicalAltsROk sig g q alts cs ts i d Zero r ->
        LogicalHasType sig g L0 (ECaseR q i e co r alts) r
    LTyLet ::
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g lvl1 a KType ->
        LogicalHasType sig g lvl1 e a ->
        LogicalHasType sig (ETerm a : g) lvl2 b r ->
        FreshTy Zero r ->
        LetIndexOk mp b ->
        LogicalHasType sig g lvl2 (ELet mp a e b) (lowerTy r)
    LTyAbsurd ::
        CoHas sig g co t1 t2 ->
        Apart t1 t2 ->
        LogicalKind sig g lvl r KType ->
        LogicalHasType sig g lvl (EAbsurd r co) r
    {- | A recursor-shaped fixed point over Peano data (PLAN.md, Slice 15, D1, step 3). See
    Note [Recursor-shaped fixed points over Peano data] in "DHCore.Dep.Logical.FixNat".
    -}
    LTyFixNat ::
        Is d ->
        Is m ->
        Is a ->
        Is tm ->
        Is mp ->
        Is cbs ->
        Is rB ->
        Is q ->
        Is r ->
        Is z ->
        Is tm2 ->
        Is mp2 ->
        Is a2 ->
        Is s ->
        Is tmA ->
        Is mfA ->
        Is mpA ->
        Lookup sig d (NatDecl m d) ->
        HasType sig g (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) ->
        LogicalKind sig g L0 (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) KType ->
        LogicalHasType sig (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
        LogicalHasType
            sig
            (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
            L0
            s
            (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
        LogicalHasType sig g L0 (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB))
    -- | Peano recursion on a retained argument with a nominal equation in each branch.
    LTyFixNatR ::
        Is d ->
        Is m ->
        Is a ->
        Is tm ->
        Is vis ->
        Is mp ->
        Is cbs ->
        Is rB ->
        Is q ->
        Is i ->
        Is co ->
        Is r ->
        Is z ->
        Is tm2 ->
        Is vis2 ->
        Is mp2 ->
        Is a2 ->
        Is s ->
        Is tmA ->
        Is visA ->
        Is mpA ->
        Lookup sig d (NatDecl m d) ->
        HasType sig g (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) ->
        LogicalKind sig g L0 (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) KType ->
        LogicalHasType sig (RetZeroCtx d cbs i g) L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
        LogicalHasType sig (RetSuccCtx d cbs i rB g) L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
        LogicalHasType sig g L0 (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tmA visA mpA (TCon d) (arrsTy cbs rB))
    -- | Ordinary recursion on direct fields of a declared datatype.
    LTyFixData ::
        Is d ->
        Is ks ->
        Is ts ->
        Is cbs ->
        Is b ->
        Is a ->
        Is dom ->
        Is tm ->
        Is mp ->
        Is q ->
        Is r ->
        Is alts ->
        Is tmA ->
        Is mfA ->
        Is mpA ->
        Lookup sig d (MkDecl ks cs) ->
        HasType sig g (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs b)) ->
        LogicalKind sig g L0 (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs b)) KType ->
        LogicalKArgs sig g ts ks [] ->
        FixAltsShape d (tConApp d ts) (lamsLen Zero cbs) cs alts ->
        DataPremises (FieldKinds sig) (LogicalBranch sig) (lamsLen (Succ Zero) cbs) (arrsTy cbs b) b (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : g)) alts ->
        LogicalHasType sig g L0 (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs b))
    LTy0To1 ::
        LogicalHasType sig g L0 e a ->
        LogicalHasType sig g L1 e a

-- | Embed a logical index kind witness into kernel 'WfKind'.
logicalIdxToWfKind ::
    foreach (sig :: Sig) ->
    LogicalWfIdxKind sig g k ->
    WfKind sig g k
logicalIdxToWfKind _ LWIKPrim = WfKPrimIndex
logicalIdxToWfKind sig (LWIKTy ka) = WfKTy (logicalToHasKind sig ka)

-- | Embed logical datatype arguments into kernel 'KArgs'.
logicalKArgsToKArgs ::
    foreach (sig :: Sig) ->
    LogicalKArgs sig g ts ks env ->
    KArgs sig g ts ks env
logicalKArgsToKArgs _ LKArgsNil = KArgsNil
logicalKArgsToKArgs sig (LKArgsType kt rest) =
    KArgsCons (logicalToHasKind sig kt) (logicalKArgsToKArgs sig rest)
logicalKArgsToKArgs sig (LKArgsIdx ki rest) =
    KArgsCons ki (logicalKArgsToKArgs sig rest)

-- | Every 'logicalDecl' declaration is rigid.
logicalDeclRigid :: foreach (decl :: Decl) -> logicalDecl decl :~: True -> rigidDecl decl :~: True
logicalDeclRigid (MkDecl _ _) Refl = Refl
logicalDeclRigid (MkNewDecl _ _) Refl = Refl
logicalDeclRigid (MkCoDecl _ _) eq = case eq of {}
logicalDeclRigid (MkFamilyDecl _ _ _) eq = case eq of {}

-- | Embed stratified logical kinding into kernel 'HasKind'.
logicalToHasKind ::
    foreach (sig :: Sig) ->
    LogicalKind sig g lvl t k ->
    HasKind sig g t k
logicalToHasKind _ (LKVarT l) = KVarT l
logicalToHasKind _ LKMatchability = KMatchability
logicalToHasKind _ LKMultiplicity = KMultiplicity
logicalToHasKind _ LKPrim = KPrim
logicalToHasKind sig (LKArrPrim km kmp ka) = KArrPrim km kmp (logicalToHasKind sig ka)
logicalToHasKind sig (LKArr km kmp ka kb) = KArr km kmp (logicalToHasKind sig ka) (logicalToHasKind sig kb)
logicalToHasKind sig (LKPi eq kmp ka kb) = KPi eq kmp (logicalToHasKind sig ka) (logicalToHasKind sig kb)
logicalToHasKind sig (LKAllIdx km wk kb) = KAll km (logicalIdxToWfKind sig wk) (logicalToHasKind sig kb)
logicalToHasKind sig (LKAllType km kb) = KAll km WfKType (logicalToHasKind sig kb)
logicalToHasKind sig (LKCoArr k1 k2 kb) = KCoArr k1 k2 (logicalToHasKind sig kb)
logicalToHasKind sig (LKCoArrR k1 k2 kb) = KCoArrR k1 k2 (logicalToHasKind sig kb)
logicalToHasKind sig (LKConApp (Is d) (Is ts) ld lka) = case lookupVal sig ld of
    Is decl -> case logicalDeclRigid decl Refl of
        Refl -> kArgsToKind d ts (declParams decl) Refl ld (logicalKArgsToKArgs sig lka)
logicalToHasKind sig (LK0To1 k) = logicalToHasKind sig k

-- | Embed a logical runtime result witness into kernel 'RuntimeType'.
logicalToRuntimeType ::
    foreach (sig :: Sig) ->
    LogicalRuntimeType sig g lvl t ->
    RuntimeType sig g t
logicalToRuntimeType sig (LLiftedResult kt) = LiftedResult (logicalToHasKind sig kt)
logicalToRuntimeType _ LPrimitiveResult = PrimitiveResult

-- | Embed logical literal case branches into kernel 'LitBranches'.
logicalToLitBranches ::
    foreach (sig :: Sig) ->
    LogicalLitBranches sig g lvl ks es t ->
    LitBranches sig g ks es t
logicalToLitBranches _ LLBNil = LBNil
logicalToLitBranches sig (LLBCons d rest) =
    LBCons (logicalToHasType sig d) (logicalToLitBranches sig rest)

-- | Embed logical constructor arguments into kernel 'SlotsOk'.
logicalToSlotsOk ::
    foreach (sig :: Sig) ->
    LogicalSlotsOk sig g slots xs kos es env ->
    SlotsOk sig g slots xs kos es env
logicalToSlotsOk _ LSlotsNil = SlotsNil
logicalToSlotsOk sig (LSlotsExIdx kx rest) = SlotsEx kx (logicalToSlotsOk sig rest)
logicalToSlotsOk sig (LSlotsEq kco rest) = SlotsEq kco (logicalToSlotsOk sig rest)
logicalToSlotsOk sig (LSlotsEqR kco rest) = SlotsEqR kco (logicalToSlotsOk sig rest)
logicalToSlotsOk sig (LSlotsPrim de rest) = SlotsPrim (logicalToHasType sig de) (logicalToSlotsOk sig rest)
logicalToSlotsOk sig (LSlotsField de rest) = SlotsField (logicalToHasType sig de) (logicalToSlotsOk sig rest)

-- | Embed ordinary logical case alternatives into kernel 'AltsOk'.
logicalToAltsOk ::
    foreach (sig :: Sig) ->
    LogicalAltsOk sig g q alts cs ts r ->
    AltsOk sig g q alts cs ts r
logicalToAltsOk _ LAltsNil = AltsNil
logicalToAltsOk sig (LAltsCons sm d rest) = AltsCons sm (logicalToHasType sig d) (logicalToAltsOk sig rest)

-- | Embed retained logical case alternatives into kernel 'AltsROk'.
logicalToAltsROk ::
    foreach (sig :: Sig) ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    AltsROk sig g q alts cs ts i d j r
logicalToAltsROk _ LAltsRNil = AltsRNil
logicalToAltsROk sig (LAltsRCons fo fm d rest) =
    AltsRCons fo fm (logicalToHasType sig d) (logicalToAltsROk sig rest)

{- | Every term typed by the standalone logical sub-judgment is a valid
Dependent Core term under 'HasType'.
-}
logicalToHasType ::
    foreach (sig :: Sig) ->
    LogicalHasType sig g lvl e a ->
    HasType sig g e a
logicalToHasType _ (LTyVar l _) = TyVar l
logicalToHasType _ (LTyVarR l _) = TyVarR l
logicalToHasType _ (LTyVarTR l _) = TyVarTR l
logicalToHasType _ LTyMatch = TyMatch
logicalToHasType _ LTyMultOne = TyMultOne
logicalToHasType _ LTyMultMany = TyMultMany
logicalToHasType sig (LTyMultMul dp dq) = TyMultMul (logicalToHasType sig dp) (logicalToHasType sig dq)
logicalToHasType _ LTyLit = TyLit
logicalToHasType sig (LTyLam kmp ka de fr) = TyLam kmp (logicalToHasKind sig ka) (logicalToHasType sig de) fr
logicalToHasType sig (LTyLamR kmp ka kb de) = TyLamR kmp (logicalToHasKind sig ka) (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyApp df de) = TyApp (logicalToHasType sig df) (logicalToHasType sig de)
logicalToHasType sig (LTyAppR df de) = TyAppR (logicalToHasType sig df) (logicalToHasType sig de)
logicalToHasType sig (LTyTLamIdx wk kb de) =
    TyTLam (logicalIdxToWfKind sig wk) (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyTAppIdx de kt) = TyTApp (logicalToHasType sig de) kt
logicalToHasType sig (LTyTLamType kb de) = TyTLam WfKType (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyTAppType de kt) = TyTApp (logicalToHasType sig de) (logicalToHasKind sig kt)
logicalToHasType sig (LTyCoLam k1 k2 kb de) = TyCoLam k1 k2 (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyCoLamR k1 k2 kb de) = TyCoLamR k1 k2 (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyCoApp df dco) = TyCoApp (logicalToHasType sig df) dco
logicalToHasType sig (LTyCoAppR df drco) = TyCoAppR (logicalToHasType sig df) drco
logicalToHasType sig (LTyCastPrim de dco) = TyCastPrim (logicalToHasType sig de) dco
logicalToHasType sig (LTyCast de dco kt) = TyCast (logicalToHasType sig de) dco (logicalToHasKind sig kt)
logicalToHasType sig (LTyCastRPrim de drco) = TyCastRPrim (logicalToHasType sig de) drco
logicalToHasType sig (LTyCastR de drco kt) = TyCastR (logicalToHasType sig de) drco (logicalToHasKind sig kt)
logicalToHasType sig (LTyCon ld lc lka lsok) =
    TyCon (lookupAlgInd ld) lc (logicalKArgsToKArgs sig lka) (logicalToSlotsOk sig lsok)
logicalToHasType sig (LTyCaseMatch de lr dm du) =
    TyCaseMatch (logicalToHasType sig de) (logicalToRuntimeType sig lr) (logicalToHasType sig dm) (logicalToHasType sig du)
logicalToHasType sig (LTyCaseLit de lr vk lbs def) =
    TyCaseLit (logicalToHasType sig de) (logicalToRuntimeType sig lr) vk (logicalToLitBranches sig lbs) (logicalToHasType sig def)
logicalToHasType sig (LTyCase kq de ld lka lr lalts) =
    TyCase kq (logicalToHasType sig de) (lookupAlgInd ld) (logicalKArgsToKArgs sig lka) (logicalToRuntimeType sig lr) (logicalToAltsOk sig lalts)
logicalToHasType sig (LTyCaseR kq de ki dco ld lka kr lalts) =
    TyCaseR kq (logicalToHasType sig de) ki dco (lookupAlgInd ld) (logicalKArgsToKArgs sig lka) (logicalToHasKind sig kr) (logicalToAltsROk sig lalts)
logicalToHasType sig (LTyLet kmp ka de db fr li) =
    TyLet kmp (logicalToHasKind sig ka) (logicalToHasType sig de) (logicalToHasType sig db) fr li
logicalToHasType sig (LTyAbsurd dco ap kr) = TyAbsurd dco ap (logicalToHasKind sig kr)
logicalToHasType _ (LTyFixNat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dF _ _ _) = dF
logicalToHasType _ (LTyFixNatR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dF _ _ _) = dF
logicalToHasType _ (LTyFixData _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dF _ _ _ _) = dF
logicalToHasType sig (LTy0To1 d) = logicalToHasType sig d
