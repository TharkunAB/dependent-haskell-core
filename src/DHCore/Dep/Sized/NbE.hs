{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Normalization by Evaluation (NbE), productivity, and call-by-need
termination for the standalone Slice 10a-2 sized calculus.

Primary design authority: Andreas Abel (LMCS 2008, MiniAgda 2010, FICS 2012),
Andreas Abel and Brigitte Pientka (ICFP 2013; JFP 26:e2, 2016), and Andreas
Abel, Andrea Vezzosi, and Theo Winterhalter (PACMPL 1(ICFP):33, 2017 — AVW17).

See Note [AVW17 ordinal-stratified semantic domain] and
Note [First-order public boundary for TyVarTrap hygiene].
-}
module DHCore.Dep.Sized.NbE (
    -- * First-order operational and observation witnesses
    SNormalizes (..),
    SRNormalizes (..),
    SNeedNormalizes (..),
    SCanonicalMu (..),
    SCanonicalList (..),
    SCanonicalNu (..),
    StreamPrefix (..),

    -- * Normalization, canonical forms, and coinductive observation
    sizedNormalize,
    sizedNormalizeRuntime,
    sizedNormalizeNeed,
    sizedCanonicalMu,
    sizedCanonicalList,
    sizedCanonicalNu,
    sizedObserveStreamN,
    sizedObserveCoInfStreamN,
) where

import DHCore.Arith (
    Dich (..),
    Tri (..),
    dich,
    leSuccR,
    shiftVarGe,
    shiftVarLt,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
    tri,
 )
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedCompleteResult, needCompleteDirect)
import DHCore.Dep.EraseThm.Runtime (RTerm)
import DHCore.Dep.EraseThm.Step (RStepsTo, RValue)
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.Sized.Algebra (
    ExtSizeExpr (..),
    NatInf (..),
    NatInfLE (..),
    NatInfLT (..),
    SizeConstraint (..),
    SizeCtx,
    SizeEnv,
    SizeEnvOk (..),
    SizeExpr (..),
    SizeLe (..),
    SizeLt (..),
    evalExtSize (..),
    evalExtSizeShift,
    evalExtSizeSubst,
    evalExtSizeSubstAt,
    evalSize (..),
    evalSizeNat,
    evalSizeShift,
    evalSizeSubst,
    evalSizeSubstAt,
    insertNat (..),
    natInfLERefl,
    natInfLETrans,
    natInfLTLETrans,
    natToSize (..),
    noLtZero,
    shiftExtSize (..),
    shiftSize (..),
    shiftSizeCtx (..),
    shiftSizeNat,
    sizeEnvOkShift,
    sizeLeSound,
    sizeLtSound,
    substExtSize (..),
    substSize (..),
    substSizeVar (..),
 )
import DHCore.Dep.Sized.Typing (
    AltLookup (..),
    ConSizeGuard (..),
    SAltsOk (..),
    SExpr (..),
    SHasType (..),
    SHasTypes (..),
    SStep (..),
    SStepsTo,
    STyCtx,
    SValue (..),
    conAltTy (..),
    eraseSExpr (..),
    eraseSSteps,
    eraseSValue,
    fixHandleTy (..),
    lookupSAltsOk,
    sApplyConAlt (..),
    sApplyFields (..),
    sFunTys (..),
    sStepsSingle,
    sStepsTrans,
    sStepsUniqueValue,
    sValueNoStep,
    shiftSExpr (..),
    shiftSExprs (..),
    substSExpr (..),
    substSExprVar (..),
    substSExprs (..),
 )
import DHCore.Dep.Sized.Variance (
    FieldSizeOk (..),
    MuFieldOk (..),
    MuFieldsOk (..),
    NuFieldOk (..),
    NuFieldsOk (..),
    Polarity (..),
    PosSTy (..),
    PosSTys (..),
    SConSpec (..),
    SDecl (..),
    SDeclKind (..),
    SLevel (..),
    SSig,
    STy (..),
    SizeSub (..),
    SizeSubList (..),
    WfSCon (..),
    WfSCons (..),
    WfSDecl (..),
    WfSTy (..),
    WfSTys (..),
    WfSizedSig (..),
    flipPol (..),
    instConFields (..),
    instExtParam (..),
    instExtParamFin (..),
    instExtParamIf (..),
    instSTyParams (..),
    instSTysParams (..),
    isContravariant (..),
    isCovariant (..),
    joinPol (..),
    lenSSig (..),
    lenSTys (..),
    lookupWfSDecl,
    nthSTy (..),
    paramVars (..),
    paramVarsFrom (..),
    polIfEq (..),
    shiftSTySize (..),
    shiftSTyType (..),
    shiftSTysSize (..),
    shiftSTysType (..),
    sizePolExt (..),
    sizePolOf (..),
    sizePolOfList (..),
    sizePolSize (..),
    substSTySize (..),
    substSTyType (..),
    substSTyVar (..),
    substSTysSize (..),
    substSTysType (..),
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Nat.Order.Dependent (
    LE (..),
    LTNat,
    leRefl,
    leTrans,
    ltLeTrans,
    ltSuccToLe,
    ltToLe,
    notLtZero,
 )
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [AVW17 ordinal-stratified semantic domain]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Abel (LMCS 2008, FICS 2012), Abel & Pientka (JFP 2016), and AVW17
(ICFP 2017), every Level-0 sized type denotes a family of closed-expression
predicates indexed by a finite 'SizeEnv' (@Red0 :: SSig -> STy -> SizeEnv ->
SExpr -> Type@):

  * Non-recursive type formers ('RedUnit', 'RedBool', 'RedNat', 'RedProd',
    'RedArr', 'RedAllSize', 'RedLtArr', 'RedLeArr', 'RedDelay', 'SListVal')
    are plain strictly positive datatypes that never mention 'Red0'.
  * Inductive sized datatypes ('MuValFin' / 'MuVal') and coinductive sized
    datatypes ('NuValFin' / 'NuVal') store their non-recursive base field
    predicates in a binary tree 'Bin (SizeEnv -> SExpr -> Type)' rather than
    calling 'Red0' recursively. At finite ordinals @FinNat n@, both 'MuValFin'
    and 'NuValFin' stratify on @n :: Nat@; at the limit ordinal @Infty@,
    'MuInfty' is an existential union over all finite @n@ while 'NuInfty' is
    a universal intersection over all finite @n@.
  * Level-1 predicative Rank-1 polymorphism ('Red1') layers strictly above
    'Red0' and instantiates 'STAllType' only at closed 'SL0' types.

Every datatype in this module is strictly positive and every proof is
structurally total under GHC's size-change termination checker without
metatheoretic coinduction or axioms.
-}

{- Note [First-order public boundary for TyVarTrap hygiene]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
All higher-order semantic predicates (@SizeEnv -> SExpr -> Type@), the closed
type family 'Red0', and the 'Red1' GADT remain module-private. The module
exports only first-order operational witnesses ('SNormalizes', 'SRNormalizes',
'SNeedNormalizes', 'SCanonicalMu', 'SCanonicalList', 'SCanonicalNu',
'StreamPrefix') and top-level theorems, ensuring zero higher-kinded interface
unfoldings leak into client modules at @-O2@.
-}

--------------------------------------------------------------------------------
-- Section 1: Public operational witnesses and reduction congruences
--------------------------------------------------------------------------------

-- | Weak-head normalization witness in the standalone sized calculus.
data SNormalizes (e :: SExpr) where
    MkSNormalizes ::
        forall e.
        foreach (v :: SExpr) ->
        SStepsTo e v ->
        SValue v ->
        SNormalizes e

-- | Weak-head normalization witness in the erased call-by-name runtime calculus.
data SRNormalizes (r :: RTerm) where
    MkSRNormalizes ::
        forall r.
        foreach (rv :: RTerm) ->
        RStepsTo r rv ->
        RValue rv ->
        SRNormalizes r

-- | Call-by-need normalization witness with a head-matching 'Answer'.
data SNeedNormalizes (r :: RTerm) where
    MkSNeedNormalizes ::
        forall r.
        foreach (rv :: RTerm) ->
        RStepsTo r rv ->
        RValue rv ->
        NeedCompleteResult r rv ->
        SNeedNormalizes r

-- | Canonical constructor witness for an inductive sized datatype.
data SCanonicalMu (d :: Nat) (cons :: List SConSpec) (e :: SExpr) where
    MkSCanonicalMu ::
        forall d cons e.
        foreach (c :: Nat) (hasEx :: Bool) (fs :: List STy) (es :: List SExpr) ->
        Lookup cons c (MkSCon hasEx fs) ->
        SStepsTo e (SECon d c hasEx es) ->
        SCanonicalMu d cons e

-- | Canonical constructor witness for a built-in sized list.
data SCanonicalList (e :: SExpr) where
    SCLNil :: SStepsTo e SENil -> SCanonicalList e
    SCLCons ::
        forall e.
        foreach (x :: SExpr) (xs :: SExpr) ->
        SStepsTo e (SECons x xs) ->
        SCanonicalList e

-- | Canonical constructor witness for a coinductive sized datatype.
data SCanonicalNu (d :: Nat) (cons :: List SConSpec) (e :: SExpr) where
    MkSCanonicalNu ::
        forall d cons e.
        foreach (c :: Nat) (fs :: List STy) (es :: List SExpr) ->
        Lookup cons c (MkSCon False fs) ->
        SStepsTo e (SECon d c False es) ->
        SCanonicalNu d cons e

-- | Finite prefix observation of @n@ elements of a coinductive stream.
data StreamPrefix (d :: Nat) (n :: Nat) (e :: SExpr) where
    SPZero :: StreamPrefix d Zero e
    SPSucc ::
        forall d e n.
        foreach (hd :: SExpr) (tl :: SExpr) ->
        SStepsTo e (SECon d Zero False [hd, tl]) ->
        SNormalizes hd ->
        StreamPrefix d n (SEForce tl) ->
        StreamPrefix d (Succ n) e

-- | Prepend multi-step reduction to a normalization witness.
normExpand :: SStepsTo e1 e2 -> SNormalizes e2 -> SNormalizes e1
normExpand s (MkSNormalizes v st val) = MkSNormalizes v (sStepsTrans s st) val

-- | Congruence helpers lifting 'SStepsTo' through evaluation contexts.
sStepsIfScrut :: SStepsTo e e' -> SStepsTo (SEIf e t f) (SEIf e' t f)
sStepsIfScrut StarRefl = StarRefl
sStepsIfScrut (StarStep s rest) = StarStep (SSIfScrut s) (sStepsIfScrut rest)

sStepsNatCaseScrut :: SStepsTo e e' -> SStepsTo (SENatCase e z sn) (SENatCase e' z sn)
sStepsNatCaseScrut StarRefl = StarRefl
sStepsNatCaseScrut (StarStep s rest) = StarStep (SSNatCaseScrut s) (sStepsNatCaseScrut rest)

sStepsFstScrut :: SStepsTo p p' -> SStepsTo (SEFst p) (SEFst p')
sStepsFstScrut StarRefl = StarRefl
sStepsFstScrut (StarStep s rest) = StarStep (SSFstScrut s) (sStepsFstScrut rest)

sStepsSndScrut :: SStepsTo p p' -> SStepsTo (SESnd p) (SESnd p')
sStepsSndScrut StarRefl = StarRefl
sStepsSndScrut (StarStep s rest) = StarStep (SSSndScrut s) (sStepsSndScrut rest)

sStepsAppL :: SStepsTo f f' -> SStepsTo (SEApp f e) (SEApp f' e)
sStepsAppL StarRefl = StarRefl
sStepsAppL (StarStep s rest) = StarStep (SSAppL s) (sStepsAppL rest)

sStepsSAppCong :: SStepsTo f f' -> SStepsTo (SESApp f) (SESApp f')
sStepsSAppCong StarRefl = StarRefl
sStepsSAppCong (StarStep s rest) = StarStep (SSSAppCong s) (sStepsSAppCong rest)

sStepsLtAppCong :: SStepsTo f f' -> SStepsTo (SELtApp f) (SELtApp f')
sStepsLtAppCong StarRefl = StarRefl
sStepsLtAppCong (StarStep s rest) = StarStep (SSLtAppCong s) (sStepsLtAppCong rest)

sStepsLeAppCong :: SStepsTo f f' -> SStepsTo (SELeApp f) (SELeApp f')
sStepsLeAppCong StarRefl = StarRefl
sStepsLeAppCong (StarStep s rest) = StarStep (SSLeAppCong s) (sStepsLeAppCong rest)

sStepsForceCong :: SStepsTo e e' -> SStepsTo (SEForce e) (SEForce e')
sStepsForceCong StarRefl = StarRefl
sStepsForceCong (StarStep s rest) = StarStep (SSForceCong s) (sStepsForceCong rest)

sStepsListCaseScrut :: SStepsTo e e' -> SStepsTo (SEListCase e n cs) (SEListCase e' n cs)
sStepsListCaseScrut StarRefl = StarRefl
sStepsListCaseScrut (StarStep s rest) = StarStep (SSListCaseScrut s) (sStepsListCaseScrut rest)

sStepsCaseScrut :: SStepsTo e e' -> SStepsTo (SECase e alts) (SECase e' alts)
sStepsCaseScrut StarRefl = StarRefl
sStepsCaseScrut (StarStep s rest) = StarStep (SSCaseScrut s) (sStepsCaseScrut rest)

sStepsTAppCong :: SStepsTo f f' -> SStepsTo (SETApp f) (SETApp f')
sStepsTAppCong StarRefl = StarRefl
sStepsTAppCong (StarStep s rest) = StarStep (SSTAppCong s) (sStepsTAppCong rest)

--------------------------------------------------------------------------------
-- Section 2: Binary predicate trees, field codes, and semantic domain
--------------------------------------------------------------------------------

-- | Binary tree holding compiled base field types or semantic predicates.
data Bin a
    = BEmpty
    | BLeaf a
    | BNode (Bin a) (Bin a)
    deriving (Eq, Show)

-- | First-order path addressing a subtree inside a uniform 'Bin' predicate tree.
data BinPath
    = BPHere
    | BPL BinPath
    | BPR BinPath
    deriving (Eq, Show)

-- | First-order constructor lookup recording the exact 'BinPath' into a uniform predicate tree.
type LookupPath :: forall a. List a -> Nat -> BinPath -> BinPath -> a -> Type
data LookupPath xs c base p x where
    LPHere :: LookupPath (x : xs) Zero base (BPL base) x
    LPThere :: LookupPath xs c (BPR base) p x -> LookupPath (y : xs) (Succ c) base p x

-- | Uniqueness of 'LookupPath' at the same constructor index.
lookupPathUnique ::
    LookupPath xs c base p1 x1 ->
    LookupPath xs c base p2 x2 ->
    Tuple2 (p1 :~: p2) (x1 :~: x2)
lookupPathUnique LPHere LPHere = (Refl, Refl)
lookupPathUnique (LPThere l1) (LPThere l2) = lookupPathUnique l1 l2

-- | Boolean disjunction helper with direct equations for type-level reduction.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Test whether declaration index @d@ occurs inside an 'STy'.
mentionsDecl :: Nat -> STy -> Bool
mentionsDecl _ (STVar _) = False
mentionsDecl _ STUnit = False
mentionsDecl _ STBool = False
mentionsDecl _ STNat = False
mentionsDecl d (STProd a b) = orBool (mentionsDecl d a) (mentionsDecl d b)
mentionsDecl d (STArr a b) = orBool (mentionsDecl d a) (mentionsDecl d b)
mentionsDecl d (STAllSize b) = mentionsDecl d b
mentionsDecl d (STLtArr _ _ b) = mentionsDecl d b
mentionsDecl d (STLeArr _ _ b) = mentionsDecl d b
mentionsDecl d (STDelayed _ b) = mentionsDecl d b
mentionsDecl d (STList _ a) = mentionsDecl d a
mentionsDecl d (STMu d' _ as) = orBool (eqNat d d') (mentionsDeclList d as)
mentionsDecl d (STNu d' _ as) = orBool (eqNat d d') (mentionsDeclList d as)
mentionsDecl d (STAllType b) = mentionsDecl d b

-- | Test whether declaration index @d@ occurs inside a list of 'STy'.
mentionsDeclList :: Nat -> List STy -> Bool
mentionsDeclList _ [] = False
mentionsDeclList d (t : ts) = orBool (mentionsDecl d t) (mentionsDeclList d ts)

-- | Type synonym substituting payload parameters @args@ under one size binder @SVar Zero@.
type SubstPayloadUnder1 args f = instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f

-- | Helper evaluating a size variable of depth 1 at @m :: Nat@.
evalFieldSize1Var :: Nat -> Nat -> NatInf
evalFieldSize1Var m Zero = FinNat m
evalFieldSize1Var _ (Succ _) = FinNat Zero

-- | Helper evaluating a finite field size of depth 1 at @m :: Nat@.
evalFieldSize1Fin :: Nat -> SizeExpr -> NatInf
evalFieldSize1Fin _ Size0 = FinNat Zero
evalFieldSize1Fin m (SVar v) = evalFieldSize1Var m v
evalFieldSize1Fin _ (SizeUp _) = FinNat Zero
evalFieldSize1Fin _ (SizeMax _ _) = FinNat Zero

-- | Evaluate a field size of depth 1 (@Size0@, @Infty@, or @SVar Zero@) at @m :: Nat@.
evalFieldSize1 :: Nat -> ExtSizeExpr -> NatInf
evalFieldSize1 _ EInfty = Infty
evalFieldSize1 m (EFin s) = evalFieldSize1Fin m s

-- | Compiled syntactic code for an inductive constructor field.
data MuCode
    = MCBaseNoEx
    | MCBaseEx
    | MCSelf
    | MCList ExtSizeExpr MuCode
    | MCProd MuCode MuCode
    | MCArr MuCode
    deriving (Eq, Show)

-- | Helper compiling a recursive inductive constructor field when @mentionsDecl d f@ is 'True'.
muFieldCodeRec :: Nat -> STy -> MuCode
muFieldCodeRec _ (STMu _ _ _) = MCSelf
muFieldCodeRec d (STList s inner) = MCList s (muFieldCode d True inner)
muFieldCodeRec d (STProd a b) = MCProd (muFieldCode d True a) (muFieldCode d True b)
muFieldCodeRec d (STArr _ b) = MCArr (muFieldCode d True b)
muFieldCodeRec _ _ = MCBaseEx

-- | Helper dispatching 'muFieldCode' on @mentionsDecl d f@.
muFieldCodeIf :: Bool -> Nat -> STy -> MuCode
muFieldCodeIf False _ _ = MCBaseEx
muFieldCodeIf True d f = muFieldCodeRec d f

-- | Compile an inductive constructor field to its 'MuCode'.
muFieldCode :: Nat -> Bool -> STy -> MuCode
muFieldCode _ False _ = MCBaseNoEx
muFieldCode d True f = muFieldCodeIf (mentionsDecl d f) d f

-- | Compile a list of inductive constructor fields to 'MuCode's.
muFieldsCodes :: Nat -> Bool -> List STy -> List MuCode
muFieldsCodes _ _ [] = []
muFieldsCodes d hasEx (f : fs) = muFieldCode d hasEx f : muFieldsCodes d hasEx fs

-- | Compile one inductive constructor specification to '(Bool, List MuCode)'.
muConCode :: Nat -> SConSpec -> Tuple2 Bool (List MuCode)
muConCode d (MkSCon hasEx fs) = (hasEx, muFieldsCodes d hasEx fs)

-- | Compile all constructors of an inductive declaration to '(Bool, List MuCode)'.
muConsCodes :: Nat -> List SConSpec -> List (Tuple2 Bool (List MuCode))
muConsCodes _ [] = []
muConsCodes d (c : cs) = muConCode d c : muConsCodes d cs

-- | Helper compiling a recursive inductive constructor field tree when @mentionsDecl d f@ is 'True'.
muFieldTreeRec :: Nat -> List STy -> STy -> Bin STy
muFieldTreeRec _ _ (STMu _ _ _) = BEmpty
muFieldTreeRec d args (STList _ inner) = muFieldTree d True args inner
muFieldTreeRec d args (STProd a b) = BNode (muFieldTree d True args a) (muFieldTree d True args b)
muFieldTreeRec d args (STArr a b) = BNode (BLeaf a) (muFieldTree d True args b)
muFieldTreeRec _ args f = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f)

-- | Helper dispatching 'muFieldTree' on @mentionsDecl d f@.
muFieldTreeIf :: Bool -> Nat -> List STy -> STy -> Bin STy
muFieldTreeIf False _ args f = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f)
muFieldTreeIf True d args f = muFieldTreeRec d args f

-- | Compile an inductive constructor field to its base-type 'Bin' tree.
muFieldTree :: Nat -> Bool -> List STy -> STy -> Bin STy
muFieldTree _ False args f = BLeaf (instSTyParams Zero args (EFin Size0) f)
muFieldTree d True args f = muFieldTreeIf (mentionsDecl d f) d args f

-- | Compile a list of inductive constructor fields to a 'Bin' tree.
muFieldsTree :: Nat -> Bool -> List STy -> List STy -> Bin STy
muFieldsTree _ _ _ [] = BEmpty
muFieldsTree d hasEx args (f : fs) = BNode (muFieldTree d hasEx args f) (muFieldsTree d hasEx args fs)

-- | Compile one inductive constructor specification to a 'Bin' tree.
muConTree :: Nat -> List STy -> SConSpec -> Bin STy
muConTree d args (MkSCon hasEx fs) = muFieldsTree d hasEx args fs

-- | Compile all constructors of an inductive declaration to a 'Bin' tree.
muConsTree :: Nat -> List STy -> List SConSpec -> Bin STy
muConsTree _ _ [] = BEmpty
muConsTree d args (c : cs) = BNode (muConTree d args c) (muConsTree d args cs)

-- | Compiled syntactic code for a coinductive constructor field.
data NuCode
    = NCBase
    | NCDelaySelf
    | NCDelayArr
    deriving (Eq, Show)

-- | Helper dispatching 'nuFieldCode' on the codomain of a delayed arrow.
nuDelayArrCode :: STy -> NuCode
nuDelayArrCode (STNu _ _ _) = NCDelayArr
nuDelayArrCode _ = NCBase

-- | Helper dispatching 'nuFieldCode' on the body of a delayed field.
nuDelayCode :: STy -> NuCode
nuDelayCode (STNu _ _ _) = NCDelaySelf
nuDelayCode (STArr _ b) = nuDelayArrCode b
nuDelayCode _ = NCBase

-- | Compile a coinductive constructor field to its 'NuCode'.
nuFieldCode :: STy -> NuCode
nuFieldCode (STDelayed _ inner) = nuDelayCode inner
nuFieldCode _ = NCBase

-- | Compile a list of coinductive constructor fields to 'NuCode's.
nuFieldsCodes :: List STy -> List NuCode
nuFieldsCodes [] = []
nuFieldsCodes (f : fs) = nuFieldCode f : nuFieldsCodes fs

-- | Compile one coinductive constructor specification to 'List NuCode'.
nuConCode :: SConSpec -> List NuCode
nuConCode (MkSCon _ fs) = nuFieldsCodes fs

-- | Compile all constructors of a coinductive declaration to 'List (List NuCode)'.
nuConsCodes :: List SConSpec -> List (List NuCode)
nuConsCodes [] = []
nuConsCodes (c : cs) = nuConCode c : nuConsCodes cs

-- | Helper dispatching 'nuFieldTree' on the codomain of a delayed arrow.
nuDelayArrTree :: List STy -> ExtSizeExpr -> STy -> STy -> Bin STy
nuDelayArrTree _ _ a (STNu _ _ _) = BLeaf a
nuDelayArrTree args s a b = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) (STDelayed s (STArr a b)))

-- | Helper dispatching 'nuFieldTree' on the body of a delayed field.
nuDelayTree :: List STy -> ExtSizeExpr -> STy -> Bin STy
nuDelayTree _ _ (STNu _ _ _) = BEmpty
nuDelayTree args s (STArr a b) = nuDelayArrTree args s a b
nuDelayTree args s inner = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) (STDelayed s inner))

-- | Compile a coinductive constructor field to its 'Bin' tree.
nuFieldTree :: List STy -> STy -> Bin STy
nuFieldTree args (STDelayed s inner) = nuDelayTree args s inner
nuFieldTree args f = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f)

-- | Compile a list of coinductive constructor fields to a 'Bin' tree.
nuFieldsTree :: List STy -> List STy -> Bin STy
nuFieldsTree _ [] = BEmpty
nuFieldsTree args (f : fs) = BNode (nuFieldTree args f) (nuFieldsTree args fs)

-- | Compile one coinductive constructor specification to a 'Bin' tree.
nuConTree :: List STy -> SConSpec -> Bin STy
nuConTree args (MkSCon _ fs) = nuFieldsTree args fs

-- | Compile all constructors of a coinductive declaration to a 'Bin' tree.
nuConsTree :: List STy -> List SConSpec -> Bin STy
nuConsTree _ [] = BEmpty
nuConsTree args (c : cs) = BNode (nuConTree args c) (nuConsTree args cs)

-- | Extract the constructor list of an 'SDecl'.
declCons :: SDecl -> List SConSpec
declCons (MkSDecl _ _ cons) = cons

-- | Helper dispatching 'lookupDeclCons' on the declaration index @Nat@.
lookupDeclConsAt :: SDecl -> SSig -> Nat -> List SConSpec
lookupDeclConsAt d _ Zero = declCons d
lookupDeclConsAt _ ds (Succ i) = lookupDeclCons ds i

-- | Look up the constructor list of declaration @d@ in @sig@.
lookupDeclCons :: SSig -> Nat -> List SConSpec
lookupDeclCons [] _ = []
lookupDeclCons (d : ds) i = lookupDeclConsAt d ds i

-- | Compiled inductive constructor codes for declaration @d@.
type MuDeclCodes sig d = muConsCodes d (lookupDeclCons sig d)

-- | Compiled inductive base-type tree for declaration @d@ at payload arguments @args@.
type MuDeclTree sig d args = muConsTree d args (lookupDeclCons sig d)

-- | Compiled coinductive constructor codes for declaration @d@.
type NuDeclCodes sig d = nuConsCodes (lookupDeclCons sig d)

-- | Compiled coinductive base-type tree for declaration @d@ at payload arguments @args@.
type NuDeclTree sig d args = nuConsTree args (lookupDeclCons sig d)

--------------------------------------------------------------------------------
-- Non-recursive Level-0 semantic combinators (all SizeEnv -> SExpr -> Type)
--------------------------------------------------------------------------------

-- | Reducibility for 'STUnit'.
type RedUnit :: SizeEnv -> SExpr -> Type
data RedUnit rho e where
    MkRedUnit :: SStepsTo e SEUnit -> RedUnit rho e

-- | Reducibility for 'STBool'.
type RedBool :: SizeEnv -> SExpr -> Type
data RedBool rho e where
    MkRedBool :: forall rho e. foreach (b :: Bool) -> SStepsTo e (SEBool b) -> RedBool rho e

-- | Reducibility for 'STNat'.
type RedNat :: SizeEnv -> SExpr -> Type
data RedNat rho e where
    MkRedNatZ :: SStepsTo e SEZero -> RedNat rho e
    MkRedNatS :: forall rho e. foreach (n :: SExpr) -> SStepsTo e (SESucc n) -> RedNat rho n -> RedNat rho e

-- | Reducibility for 'STProd'.
type RedProd :: (SizeEnv -> SExpr -> Type) -> (SizeEnv -> SExpr -> Type) -> SizeEnv -> SExpr -> Type
data RedProd pa pb rho e where
    MkRedProd ::
        forall pa pb rho e.
        foreach (a :: SExpr) (b :: SExpr) ->
        SStepsTo e (SEPair a b) ->
        pa rho a ->
        pb rho b ->
        RedProd pa pb rho e

-- | Reindex phantom 'SizeEnv' on 'RedUnit'.
redUnitCast :: RedUnit rho1 e -> RedUnit rho2 e
redUnitCast (MkRedUnit st) = MkRedUnit st

-- | Reindex phantom 'SizeEnv' on 'RedBool'.
redBoolCast :: RedBool rho1 e -> RedBool rho2 e
redBoolCast (MkRedBool b st) = MkRedBool b st

-- | Eliminate a 'RedBool' witness at variable indices.
elimRedBool ::
    RedBool rho e ->
    (SStepsTo e (SEBool True) -> r) ->
    (SStepsTo e (SEBool False) -> r) ->
    r
elimRedBool (MkRedBool True st) kT _ = kT st
elimRedBool (MkRedBool False st) _ kF = kF st

-- | Reindex phantom 'SizeEnv' on 'RedNat'.
redNatCast :: RedNat rho1 e -> RedNat rho2 e
redNatCast (MkRedNatZ st) = MkRedNatZ st
redNatCast (MkRedNatS n st r) = MkRedNatS n st (redNatCast r)

-- | Eliminate a 'RedNat' witness at variable indices.
elimRedNat ::
    RedNat rho e ->
    (SStepsTo e SEZero -> r) ->
    (foreach (n :: SExpr) -> SStepsTo e (SESucc n) -> RedNat rho n -> r) ->
    r
elimRedNat (MkRedNatZ st) kZ _ = kZ st
elimRedNat (MkRedNatS n st rn) _ kS = kS n st rn

-- | Map component predicates across 'RedProd' without matching on computed indices.
mapRedProd ::
    (forall x. pa1 rho1 x -> pa2 rho2 x) ->
    (forall y. pb1 rho1 y -> pb2 rho2 y) ->
    RedProd pa1 pb1 rho1 e ->
    RedProd pa2 pb2 rho2 e
mapRedProd fa fb (MkRedProd a b st ra rb) = MkRedProd a b st (fa ra) (fb rb)

-- | Zip two 'RedProd' witnesses for the same expression @e@.
zipRedProd ::
    (forall x. pa1 rho1 x -> pa2 rho2 x -> pa3 rho3 x) ->
    (forall y. pb1 rho1 y -> pb2 rho2 y -> pb3 rho3 y) ->
    RedProd pa1 pb1 rho1 e ->
    RedProd pa2 pb2 rho2 e ->
    RedProd pa3 pb3 rho3 e
zipRedProd fa fb (MkRedProd ea eb st0 ra0 rb0) (MkRedProd _ _ st1 ra1 rb1) =
    case sStepsUniqueValue st0 SVPair st1 SVPair of
        Refl -> MkRedProd ea eb st1 (fa ra0 ra1) (fb rb0 rb1)

-- | Eliminate a 'RedProd' witness at variable indices.
elimRedProd ::
    RedProd pa pb rho e ->
    (foreach (ea :: SExpr) (eb :: SExpr) -> SStepsTo e (SEPair ea eb) -> pa rho ea -> pb rho eb -> r) ->
    r
elimRedProd (MkRedProd ea eb st ra rb) k = k ea eb st ra rb

-- | Project the first component of a 'RedProd' witness given a pair reduction proof.
projRedProdFst :: SStepsTo e (SEPair ea eb) -> RedProd pa pb rho e -> pa rho ea
projRedProdFst st0 (MkRedProd _ _ stn ra _) = case sStepsUniqueValue st0 SVPair stn SVPair of Refl -> ra

-- | Project the second component of a 'RedProd' witness given a pair reduction proof.
projRedProdSnd :: SStepsTo e (SEPair ea eb) -> RedProd pa pb rho e -> pb rho eb
projRedProdSnd st0 (MkRedProd _ _ stn _ rb) = case sStepsUniqueValue st0 SVPair stn SVPair of Refl -> rb

-- | Reducibility for 'STArr'.
type RedArr :: (SizeEnv -> SExpr -> Type) -> (SizeEnv -> SExpr -> Type) -> SizeEnv -> SExpr -> Type
data RedArr pa pb rho e where
    MkRedArr ::
        SNormalizes e ->
        (foreach (x :: SExpr) -> pa rho x -> pb rho (SEApp e x)) ->
        RedArr pa pb rho e

-- | Reducibility for 'STAllSize'.
type RedAllSize :: (SizeEnv -> SExpr -> Type) -> SizeEnv -> SExpr -> Type
data RedAllSize pb rho e where
    MkRedAllSize ::
        SNormalizes e ->
        (foreach (m :: Nat) -> pb (m : rho) (SESApp e)) ->
        RedAllSize pb rho e

-- | Reducibility for 'STLtArr'.
type RedLtArr :: SizeExpr -> ExtSizeExpr -> (SizeEnv -> SExpr -> Type) -> SizeEnv -> SExpr -> Type
data RedLtArr i s pb rho e where
    MkRedLtArr ::
        SNormalizes e ->
        (NatInfLT (evalSize rho i) (evalExtSize rho s) -> pb rho (SELtApp e)) ->
        RedLtArr i s pb rho e

-- | Reducibility for 'STLeArr'.
type RedLeArr :: ExtSizeExpr -> ExtSizeExpr -> (SizeEnv -> SExpr -> Type) -> SizeEnv -> SExpr -> Type
data RedLeArr s1 s2 pb rho e where
    MkRedLeArr ::
        SNormalizes e ->
        (NatInfLE (evalExtSize rho s1) (evalExtSize rho s2) -> pb rho (SELeApp e)) ->
        RedLeArr s1 s2 pb rho e

-- | Reducibility for 'STDelayed'.
type RedDelay :: ExtSizeExpr -> (SizeEnv -> SExpr -> Type) -> SizeEnv -> SExpr -> Type
data RedDelay s pb rho e where
    MkRedDelay ::
        SNormalizes e ->
        (foreach (m :: Nat) -> NatInfLT m (evalExtSize rho s) -> pb (m : rho) (SEForce e)) ->
        RedDelay s pb rho e

-- | Finite-ordinal reducibility for built-in sized lists.
type SListValFin :: (SizeEnv -> SExpr -> Type) -> Nat -> SizeEnv -> SExpr -> Type
data SListValFin pa n rho e where
    SLVNil :: SStepsTo e SENil -> SListValFin pa n rho e
    SLVCons ::
        forall pa n rho e.
        foreach (m :: Nat) (x :: SExpr) (xs :: SExpr) ->
        LTNat m n ->
        SStepsTo e (SECons x xs) ->
        pa rho x ->
        SListValFin pa m rho xs ->
        SListValFin pa n rho e

-- | Ordinal-indexed reducibility for built-in sized lists.
type SListValOrd :: (SizeEnv -> SExpr -> Type) -> NatInf -> SizeEnv -> SExpr -> Type
data SListValOrd pa o rho e where
    SLVFin :: SListValFin pa n rho e -> SListValOrd pa (FinNat n) rho e
    SLVInfty :: forall pa rho e. foreach (n :: Nat) -> SListValFin pa n rho e -> SListValOrd pa Infty rho e

-- | Saturated wrapper for 'STList' matching @SizeEnv -> SExpr -> Type@.
type SListVal :: ExtSizeExpr -> (SizeEnv -> SExpr -> Type) -> SizeEnv -> SExpr -> Type
data SListVal s pa rho e where
    MkSListVal :: SListValOrd pa (evalExtSize rho s) rho e -> SListVal s pa rho e

--------------------------------------------------------------------------------
-- Strictly positive inductive ('MuVal') and coinductive ('NuVal') fixpoints
--------------------------------------------------------------------------------

-- | Left child projection on a semantic predicate tree (never mentions 'Red0').
type family BinLeft (bt :: Bin (SizeEnv -> SExpr -> Type)) :: Bin (SizeEnv -> SExpr -> Type) where
    BinLeft (BNode l _) = l
    BinLeft _ = BEmpty

-- | Right child projection on a semantic predicate tree (never mentions 'Red0').
type family BinRight (bt :: Bin (SizeEnv -> SExpr -> Type)) :: Bin (SizeEnv -> SExpr -> Type) where
    BinRight (BNode _ r) = r
    BinRight _ = BEmpty

-- | Leaf predicate projection on a semantic predicate tree (never mentions 'Red0').
type family BinLeaf (bt :: Bin (SizeEnv -> SExpr -> Type)) :: SizeEnv -> SExpr -> Type where
    BinLeaf (BLeaf f) = f
    BinLeaf _ = RedUnit

-- | Bottom-up subtree projection along a 'BinPath' (never mentions 'Red0').
type family BinSub (bt :: Bin (SizeEnv -> SExpr -> Type)) (p :: BinPath) :: Bin (SizeEnv -> SExpr -> Type) where
    BinSub bt BPHere = bt
    BinSub bt (BPL p) = BinLeft (BinSub bt p)
    BinSub bt (BPR p) = BinRight (BinSub bt p)

-- | Leaf predicate lookup at 'BinPath' inside a uniform predicate tree.
type BinAt bt p = BinLeaf (BinSub bt p)

-- | First-order kind tag for inductive predicate-tree morphisms.
data MuBinKind
    = MKDecl (List (Tuple2 Bool (List MuCode)))
    | MKFields (List MuCode)
    | MKField MuCode

-- | First-order kind tag for coinductive predicate-tree morphisms.
data NuBinKind
    = NKDecl (List (List NuCode))
    | NKFields (List NuCode)
    | NKField NuCode

-- | Strictly positive interpretation of one inductive constructor field (uniform in @root@).
type InterpMu ::
    Bin (SizeEnv -> SExpr -> Type) ->
    Nat ->
    List (Tuple2 Bool (List MuCode)) ->
    Nat ->
    Nat ->
    BinPath ->
    MuCode ->
    SizeEnv ->
    SExpr ->
    Type
data InterpMu root d cons n m p code rho e where
    IMBaseNoEx :: BinAt root p rho e -> InterpMu root d cons n m p MCBaseNoEx rho e
    IMBaseEx :: BinAt root p (m : rho) e -> InterpMu root d cons n m p MCBaseEx rho e
    IMSelf :: LTNat m n -> MuValFin root d cons m rho e -> InterpMu root d cons n m p MCSelf rho e
    IMList ::
        SListValOrd (InterpMu root d cons n m p inner) (evalFieldSize1 m s) rho e ->
        InterpMu root d cons n m p (MCList s inner) rho e
    IMProd ::
        RedProd (InterpMu root d cons n m (BPL p) c1) (InterpMu root d cons n m (BPR p) c2) rho e ->
        InterpMu root d cons n m p (MCProd c1 c2) rho e
    IMArr ::
        SNormalizes e ->
        (foreach (x :: SExpr) -> BinAt root (BPL p) rho x -> InterpMu root d cons n m (BPR p) c2 rho (SEApp e x)) ->
        InterpMu root d cons n m p (MCArr c2) rho e

-- | Pointwise interpretation of an inductive constructor's field list (uniform in @root@).
type InterpMuFields ::
    Bin (SizeEnv -> SExpr -> Type) ->
    Nat ->
    List (Tuple2 Bool (List MuCode)) ->
    Nat ->
    Nat ->
    BinPath ->
    List MuCode ->
    SizeEnv ->
    List SExpr ->
    Type
data InterpMuFields root d cons n m p codes rho es where
    IMFsNil :: InterpMuFields root d cons n m p [] rho []
    IMFsCons ::
        InterpMu root d cons n m (BPL p) code rho e ->
        InterpMuFields root d cons n m (BPR p) codes rho es ->
        InterpMuFields root d cons n m p (code : codes) rho (e : es)

-- | Finite-ordinal semantic interpretation of a sized inductive datatype @Mu d n@.
type MuValFin :: Bin (SizeEnv -> SExpr -> Type) -> Nat -> List (Tuple2 Bool (List MuCode)) -> Nat -> SizeEnv -> SExpr -> Type
data MuValFin root d cons n rho e where
    MkMuValFinNoEx ::
        forall root d cons n rho e p.
        foreach (c :: Nat) (codes :: List MuCode) (es :: List SExpr) ->
        LookupPath cons c BPHere p (False, codes) ->
        SStepsTo e (SECon d c False es) ->
        InterpMuFields root d cons n Zero p codes rho es ->
        MuValFin root d cons n rho e
    MkMuValFinEx ::
        forall root d cons n rho e p.
        foreach (c :: Nat) (codes :: List MuCode) (m :: Nat) (es :: List SExpr) ->
        LookupPath cons c BPHere p (True, codes) ->
        LTNat m n ->
        SStepsTo e (SECon d c True es) ->
        InterpMuFields root d cons n m p codes rho es ->
        MuValFin root d cons n rho e

-- | Extended-ordinal semantic interpretation of a sized inductive datatype @Mu d o@.
type MuValOrd :: Bin (SizeEnv -> SExpr -> Type) -> Nat -> List (Tuple2 Bool (List MuCode)) -> NatInf -> SizeEnv -> SExpr -> Type
data MuValOrd root d cons o rho e where
    MuFin :: MuValFin root d cons n rho e -> MuValOrd root d cons (FinNat n) rho e
    MuInfty :: forall root d cons rho e. foreach (n :: Nat) -> MuValFin root d cons n rho e -> MuValOrd root d cons Infty rho e

-- | Saturated wrapper for 'STMu' matching @SizeEnv -> SExpr -> Type@.
type MuVal :: Nat -> Bin (SizeEnv -> SExpr -> Type) -> List (Tuple2 Bool (List MuCode)) -> ExtSizeExpr -> SizeEnv -> SExpr -> Type
data MuVal d root cons s rho e where
    MkMuVal :: MuValOrd root d cons (evalExtSize rho s) rho e -> MuVal d root cons s rho e

-- | Strictly positive interpretation of one coinductive constructor field (uniform in @root@).
type InterpNu ::
    Bin (SizeEnv -> SExpr -> Type) ->
    Nat ->
    List (List NuCode) ->
    Nat ->
    BinPath ->
    NuCode ->
    SizeEnv ->
    SExpr ->
    Type
data InterpNu root d cons n p code rho e where
    INBase :: BinAt root p (n : rho) e -> InterpNu root d cons n p NCBase rho e
    INDelaySelf ::
        SNormalizes e ->
        (foreach (m :: Nat) -> LTNat m n -> NuValFin root d cons m rho (SEForce e)) ->
        InterpNu root d cons n p NCDelaySelf rho e
    INDelayArr ::
        SNormalizes e ->
        (foreach (m :: Nat) -> LTNat m n -> RedArr (BinAt root p) (NuValFin root d cons m) rho (SEForce e)) ->
        InterpNu root d cons n p NCDelayArr rho e

-- | Pointwise interpretation of a coinductive constructor's field list (uniform in @root@).
type InterpNuFields ::
    Bin (SizeEnv -> SExpr -> Type) ->
    Nat ->
    List (List NuCode) ->
    Nat ->
    BinPath ->
    List NuCode ->
    SizeEnv ->
    List SExpr ->
    Type
data InterpNuFields root d cons n p codes rho es where
    INFsNil :: InterpNuFields root d cons n p [] rho []
    INFsCons ::
        InterpNu root d cons n (BPL p) code rho e ->
        InterpNuFields root d cons n (BPR p) codes rho es ->
        InterpNuFields root d cons n p (code : codes) rho (e : es)

-- | Finite-ordinal semantic interpretation of a sized coinductive datatype @Nu d n@.
type NuValFin :: Bin (SizeEnv -> SExpr -> Type) -> Nat -> List (List NuCode) -> Nat -> SizeEnv -> SExpr -> Type
data NuValFin root d cons n rho e where
    MkNuValFin ::
        forall root d cons n rho e p.
        foreach (c :: Nat) (codes :: List NuCode) (es :: List SExpr) ->
        LookupPath cons c BPHere p codes ->
        SStepsTo e (SECon d c False es) ->
        InterpNuFields root d cons n p codes rho es ->
        NuValFin root d cons n rho e

-- | Extended-ordinal semantic interpretation of a sized coinductive datatype @Nu d o@.
type NuValOrd :: Bin (SizeEnv -> SExpr -> Type) -> Nat -> List (List NuCode) -> NatInf -> SizeEnv -> SExpr -> Type
data NuValOrd root d cons o rho e where
    NuFin :: NuValFin root d cons n rho e -> NuValOrd root d cons (FinNat n) rho e
    NuInfty :: (foreach (n :: Nat) -> NuValFin root d cons n rho e) -> NuValOrd root d cons Infty rho e

-- | Saturated wrapper for 'STNu' matching @SizeEnv -> SExpr -> Type@.
type NuVal :: Nat -> Bin (SizeEnv -> SExpr -> Type) -> List (List NuCode) -> ExtSizeExpr -> SizeEnv -> SExpr -> Type
data NuVal d root cons s rho e where
    MkNuVal :: NuValOrd root d cons (evalExtSize rho s) rho e -> NuVal d root cons s rho e

--------------------------------------------------------------------------------
-- Saturated Level-0 type family ('Red0') and strictly positive Level-1 ('Red1')
--------------------------------------------------------------------------------

-- | Level-0 semantic interpretation mapping each closed 'STy' to @SizeEnv -> SExpr -> Type@.
type family Red0 (sig :: SSig) (t :: STy) :: SizeEnv -> SExpr -> Type where
    Red0 _ (STVar _) = RedUnit
    Red0 _ STUnit = RedUnit
    Red0 _ STBool = RedBool
    Red0 _ STNat = RedNat
    Red0 sig (STProd a b) = RedProd (Red0 sig a) (Red0 sig b)
    Red0 sig (STArr a b) = RedArr (Red0 sig a) (Red0 sig b)
    Red0 sig (STAllSize b) = RedAllSize (Red0 sig b)
    Red0 sig (STLtArr i s b) = RedLtArr i s (Red0 sig b)
    Red0 sig (STLeArr s1 s2 b) = RedLeArr s1 s2 (Red0 sig b)
    Red0 sig (STDelayed s b) = RedDelay s (Red0 sig b)
    Red0 sig (STList s a) = SListVal s (Red0 sig a)
    Red0 sig (STMu d s as) = MuVal d (Red0Bin sig (MuDeclTree sig d as)) (MuDeclCodes sig d) s
    Red0 sig (STNu d s as) = NuVal d (Red0Bin sig (NuDeclTree sig d as)) (NuDeclCodes sig d) s
    Red0 _ (STAllType _) = RedUnit

-- | Map 'Red0' over a binary tree of base field types.
type family Red0Bin (sig :: SSig) (bt :: Bin STy) :: Bin (SizeEnv -> SExpr -> Type) where
    Red0Bin _ BEmpty = BEmpty
    Red0Bin sig (BLeaf t) = BLeaf (Red0 sig t)
    Red0Bin sig (BNode l r) = BNode (Red0Bin sig l) (Red0Bin sig r)

-- | Strictly positive Level-1 semantic predicate layered above 'Red0'.
type Red1 :: SSig -> SizeEnv -> STy -> SExpr -> Type
data Red1 sig rho t e where
    R1Base ::
        WfSTy sig Zero SL0 t ->
        Red0 sig t rho e ->
        Red1 sig rho t e
    R1Arr ::
        WfSTy sig Zero SL0 a ->
        SNormalizes e ->
        (foreach (x :: SExpr) -> Red0 sig a rho x -> Red1 sig rho b (SEApp e x)) ->
        Red1 sig rho (STArr a b) e
    R1AllSize ::
        SNormalizes e ->
        (foreach (m :: Nat) -> Red1 sig (m : rho) b (SESApp e)) ->
        Red1 sig rho (STAllSize b) e
    R1LtArr ::
        SNormalizes e ->
        (NatInfLT (evalSize rho i) (evalExtSize rho s) -> Red1 sig rho b (SELtApp e)) ->
        Red1 sig rho (STLtArr i s b) e
    R1LeArr ::
        SNormalizes e ->
        (NatInfLE (evalExtSize rho s1) (evalExtSize rho s2) -> Red1 sig rho b (SELeApp e)) ->
        Red1 sig rho (STLeArr s1 s2 b) e
    R1AllType ::
        SNormalizes e ->
        (foreach (u :: STy) -> WfSTy sig Zero SL0 u -> Red1 sig rho (substSTyType Zero u b) (SETApp e)) ->
        Red1 sig rho (STAllType b) e

-- | Unified reducibility predicate indexed by 'SLevel'.
type family RedAt (sig :: SSig) (lvl :: SLevel) (rho :: SizeEnv) (t :: STy) (e :: SExpr) :: Type where
    RedAt sig SL0 rho t e = Red0 sig t rho e
    RedAt sig SL1 rho t e = Red1 sig rho t e

--------------------------------------------------------------------------------
-- Section 3: Normalization, backward expansion, and Level-0/Level-1 bridge
--------------------------------------------------------------------------------

-- | Normalization of a finite sized list witness.
slistFinNorm :: SListValFin pa n rho e -> SNormalizes e
slistFinNorm (SLVNil st) = MkSNormalizes SENil st SVNil
slistFinNorm (SLVCons _ x xs _ st _ _) = MkSNormalizes (SECons x xs) st SVCons

-- | Normalization of an extended sized list witness.
slistOrdNorm :: SListValOrd pa o rho e -> SNormalizes e
slistOrdNorm (SLVFin r) = slistFinNorm r
slistOrdNorm (SLVInfty _ r) = slistFinNorm r

-- | Normalization of a finite inductive witness.
muValFinNorm :: foreach (d :: Nat) -> MuValFin root d cons n rho e -> SNormalizes e
muValFinNorm d (MkMuValFinNoEx c _ es _ st _) = MkSNormalizes (SECon d c False es) st SVCon
muValFinNorm d (MkMuValFinEx c _ _ es _ _ st _) = MkSNormalizes (SECon d c True es) st SVCon

-- | Normalization of a finite coinductive witness.
nuValFinNorm :: foreach (d :: Nat) -> NuValFin root d cons n rho e -> SNormalizes e
nuValFinNorm d (MkNuValFin c _ es _ st _) = MkSNormalizes (SECon d c False es) st SVCon

-- | Every 'Red0' witness implies weak-head normalization (O(1) structural on @t@).
red0Norm :: forall sig rho e. foreach (t :: STy) -> Red0 sig t rho e -> SNormalizes e
red0Norm (STVar _) (MkRedUnit st) = MkSNormalizes SEUnit st SVUnit
red0Norm STUnit (MkRedUnit st) = MkSNormalizes SEUnit st SVUnit
red0Norm STBool (MkRedBool b st) = MkSNormalizes (SEBool b) st SVBool
red0Norm STNat (MkRedNatZ st) = MkSNormalizes SEZero st SVZero
red0Norm STNat (MkRedNatS n st _) = MkSNormalizes (SESucc n) st SVSucc
red0Norm (STProd _ _) (MkRedProd a b st _ _) = MkSNormalizes (SEPair a b) st SVPair
red0Norm (STArr _ _) (MkRedArr norm _) = norm
red0Norm (STAllSize _) (MkRedAllSize norm _) = norm
red0Norm (STLtArr _ _ _) (MkRedLtArr norm _) = norm
red0Norm (STLeArr _ _ _) (MkRedLeArr norm _) = norm
red0Norm (STDelayed _ _) (MkRedDelay norm _) = norm
red0Norm (STList _ _) (MkSListVal r) = slistOrdNorm r
red0Norm (STMu d _ _) (MkMuVal (MuFin r)) = muValFinNorm d r
red0Norm (STMu d _ _) (MkMuVal (MuInfty _ r)) = muValFinNorm d r
red0Norm (STNu d _ _) (MkNuVal (NuFin r)) = nuValFinNorm d r
red0Norm (STNu d _ _) (MkNuVal (NuInfty fn)) = nuValFinNorm d (fn Zero)
red0Norm (STAllType _) (MkRedUnit st) = MkSNormalizes SEUnit st SVUnit

-- | Every 'Red1' witness implies weak-head normalization.
red1Norm :: forall sig rho e. foreach (t :: STy) -> Red1 sig rho t e -> SNormalizes e
red1Norm t (R1Base _ r0) = red0Norm @sig t r0
red1Norm _ (R1Arr _ norm _) = norm
red1Norm _ (R1AllSize norm _) = norm
red1Norm _ (R1LtArr norm _) = norm
red1Norm _ (R1LeArr norm _) = norm
red1Norm _ (R1AllType norm _) = norm

-- | Unified normalization extraction at 'SLevel'.
redAtNorm :: forall sig rho e. foreach (lvl :: SLevel) (t :: STy) -> RedAt sig lvl rho t e -> SNormalizes e
redAtNorm SL0 t r = red0Norm @sig t r
redAtNorm SL1 t r = red1Norm @sig t r

-- | Backward expansion on finite sized lists.
slistFinExpand :: SStepsTo e1 e2 -> SListValFin pa n rho e2 -> SListValFin pa n rho e1
slistFinExpand s (SLVNil st) = SLVNil (sStepsTrans s st)
slistFinExpand s (SLVCons m x xs lt st rx rxs) = SLVCons m x xs lt (sStepsTrans s st) rx rxs

-- | Backward expansion on extended sized lists.
slistOrdExpand :: SStepsTo e1 e2 -> SListValOrd pa o rho e2 -> SListValOrd pa o rho e1
slistOrdExpand s (SLVFin r) = SLVFin (slistFinExpand s r)
slistOrdExpand s (SLVInfty n r) = SLVInfty n (slistFinExpand s r)

-- | Backward expansion on finite inductive witnesses.
muValFinExpand :: SStepsTo e1 e2 -> MuValFin root d cons n rho e2 -> MuValFin root d cons n rho e1
muValFinExpand s (MkMuValFinNoEx c codes es lb st fs) = MkMuValFinNoEx c codes es lb (sStepsTrans s st) fs
muValFinExpand s (MkMuValFinEx c codes m es lb lt st fs) = MkMuValFinEx c codes m es lb lt (sStepsTrans s st) fs

-- | Backward expansion on finite coinductive witnesses.
nuValFinExpand :: SStepsTo e1 e2 -> NuValFin root d cons n rho e2 -> NuValFin root d cons n rho e1
nuValFinExpand s (MkNuValFin c codes es lb st fs) = MkNuValFin c codes es lb (sStepsTrans s st) fs

-- | Backward expansion for 'Red0' (structural on @t@).
red0Expand :: forall sig rho e1 e2. foreach (t :: STy) -> SStepsTo e1 e2 -> Red0 sig t rho e2 -> Red0 sig t rho e1
red0Expand (STVar _) s (MkRedUnit st) = MkRedUnit (sStepsTrans s st)
red0Expand STUnit s (MkRedUnit st) = MkRedUnit (sStepsTrans s st)
red0Expand STBool s (MkRedBool b st) = MkRedBool b (sStepsTrans s st)
red0Expand STNat s (MkRedNatZ st) = MkRedNatZ (sStepsTrans s st)
red0Expand STNat s (MkRedNatS n st r) = MkRedNatS n (sStepsTrans s st) r
red0Expand (STProd _ _) s (MkRedProd a b st ra rb) = MkRedProd a b (sStepsTrans s st) ra rb
red0Expand (STArr _ b) s (MkRedArr norm fn) =
    MkRedArr (normExpand s norm) (\x rx -> red0Expand @sig b (sStepsAppL s) (fn x rx))
red0Expand (STAllSize b) s (MkRedAllSize norm fn) =
    MkRedAllSize (normExpand s norm) (\m -> red0Expand @sig b (sStepsSAppCong s) (fn m))
red0Expand (STLtArr _ _ b) s (MkRedLtArr norm fn) =
    MkRedLtArr (normExpand s norm) (\lt -> red0Expand @sig b (sStepsLtAppCong s) (fn lt))
red0Expand (STLeArr _ _ b) s (MkRedLeArr norm fn) =
    MkRedLeArr (normExpand s norm) (\le -> red0Expand @sig b (sStepsLeAppCong s) (fn le))
red0Expand (STDelayed _ b) s (MkRedDelay norm fn) =
    MkRedDelay (normExpand s norm) (\m lt -> red0Expand @sig b (sStepsForceCong s) (fn m lt))
red0Expand (STList _ _) s (MkSListVal r) = MkSListVal (slistOrdExpand s r)
red0Expand (STMu _ _ _) s (MkMuVal (MuFin r)) = MkMuVal (MuFin (muValFinExpand s r))
red0Expand (STMu _ _ _) s (MkMuVal (MuInfty n r)) = MkMuVal (MuInfty n (muValFinExpand s r))
red0Expand (STNu _ _ _) s (MkNuVal (NuFin r)) = MkNuVal (NuFin (nuValFinExpand s r))
red0Expand (STNu _ _ _) s (MkNuVal (NuInfty fn)) = MkNuVal (NuInfty (\n -> nuValFinExpand s (fn n)))
red0Expand (STAllType _) s (MkRedUnit st) = MkRedUnit (sStepsTrans s st)

-- | Backward expansion for 'Red1'.
red1Expand :: forall sig rho e1 e2. foreach (t :: STy) -> SStepsTo e1 e2 -> Red1 sig rho t e2 -> Red1 sig rho t e1
red1Expand t s (R1Base wf r0) = R1Base wf (red0Expand @sig t s r0)
red1Expand (STArr _ b) s (R1Arr wfa norm fn) =
    R1Arr wfa (normExpand s norm) (\x rx -> red1Expand @sig b (sStepsAppL s) (fn x rx))
red1Expand (STAllSize b) s (R1AllSize norm fn) =
    R1AllSize (normExpand s norm) (\m -> red1Expand @sig b (sStepsSAppCong s) (fn m))
red1Expand (STLtArr _ _ b) s (R1LtArr norm fn) =
    R1LtArr (normExpand s norm) (\lt -> red1Expand @sig b (sStepsLtAppCong s) (fn lt))
red1Expand (STLeArr _ _ b) s (R1LeArr norm fn) =
    R1LeArr (normExpand s norm) (\le -> red1Expand @sig b (sStepsLeAppCong s) (fn le))
red1Expand (STAllType b) s (R1AllType norm fn) =
    R1AllType (normExpand s norm) (\u wfu -> red1Expand @sig (substSTyType Zero u b) (sStepsTAppCong s) (fn u wfu))

-- | Unified backward expansion at 'SLevel'.
redAtExpand :: forall sig rho e1 e2. foreach (lvl :: SLevel) (t :: STy) -> SStepsTo e1 e2 -> RedAt sig lvl rho t e2 -> RedAt sig lvl rho t e1
redAtExpand SL0 t s r = red0Expand @sig t s r
redAtExpand SL1 t s r = red1Expand @sig t s r

-- | Downgrade a 'Red1' witness at an 'SL0' type back to 'Red0'.
red1ToRed0 :: WfSTy sig Zero SL0 t -> Red1 sig rho t e -> Red0 sig t rho e
red1ToRed0 _ (R1Base _ r0) = r0
red1ToRed0 (WfSTArr _ wfb) (R1Arr _ norm fn) = MkRedArr norm (\x rx -> red1ToRed0 wfb (fn x rx))
red1ToRed0 (WfSTAllSize wfb) (R1AllSize norm fn) = MkRedAllSize norm (\m -> red1ToRed0 wfb (fn m))
red1ToRed0 (WfSTLtArr wfb) (R1LtArr norm fn) = MkRedLtArr norm (\lt -> red1ToRed0 wfb (fn lt))
red1ToRed0 (WfSTLeArr wfb) (R1LeArr norm fn) = MkRedLeArr norm (\le -> red1ToRed0 wfb (fn le))

-- | Lift a 'RedAt' witness to 'Red1'.
redAtToRed1 :: forall sig rho t e. foreach (lvl :: SLevel) -> WfSTy sig Zero lvl t -> RedAt sig lvl rho t e -> Red1 sig rho t e
redAtToRed1 SL0 wf r0 = R1Base wf r0
redAtToRed1 SL1 _ r1 = r1

-- | Extract a 'RedAt' witness from 'Red1'.
red1ToRedAt :: foreach (lvl :: SLevel) -> WfSTy sig Zero lvl t -> Red1 sig rho t e -> RedAt sig lvl rho t e
red1ToRedAt SL0 wf r1 = red1ToRed0 wf r1
red1ToRedAt SL1 _ r1 = r1

-- | Eliminate a function at 'SLevel'.
redAtApp ::
    forall sig rho a b f.
    foreach (lvl :: SLevel) (x :: SExpr) ->
    RedAt sig lvl rho (STArr a b) f ->
    Red0 sig a rho x ->
    RedAt sig lvl rho b (SEApp f x)
redAtApp SL0 x (MkRedArr _ fn) rx = fn x rx
redAtApp SL1 x (R1Base (WfSTArr _ wfb) (MkRedArr _ fn)) rx = R1Base wfb (fn x rx)
redAtApp SL1 x (R1Arr _ _ fn) rx = fn x rx

-- | Eliminate a universal size binder at 'SLevel'.
redAtSApp ::
    forall sig rho b f.
    foreach (lvl :: SLevel) (m :: Nat) ->
    RedAt sig lvl rho (STAllSize b) f ->
    RedAt sig lvl (m : rho) b (SESApp f)
redAtSApp SL0 m (MkRedAllSize _ fn) = fn m
redAtSApp SL1 m (R1Base (WfSTAllSize wfb) (MkRedAllSize _ fn)) = R1Base wfb (fn m)
redAtSApp SL1 m (R1AllSize _ fn) = fn m

-- | Eliminate a strict size-order implication at 'SLevel'.
redAtLtApp ::
    forall sig rho i s b f.
    foreach (lvl :: SLevel) ->
    RedAt sig lvl rho (STLtArr i s b) f ->
    NatInfLT (evalSize rho i) (evalExtSize rho s) ->
    RedAt sig lvl rho b (SELtApp f)
redAtLtApp SL0 (MkRedLtArr _ fn) lt = fn lt
redAtLtApp SL1 (R1Base (WfSTLtArr wfb) (MkRedLtArr _ fn)) lt = R1Base wfb (fn lt)
redAtLtApp SL1 (R1LtArr _ fn) lt = fn lt

-- | Eliminate a non-strict size-order implication at 'SLevel'.
redAtLeApp ::
    forall sig rho s1 s2 b f.
    foreach (lvl :: SLevel) ->
    RedAt sig lvl rho (STLeArr s1 s2 b) f ->
    NatInfLE (evalExtSize rho s1) (evalExtSize rho s2) ->
    RedAt sig lvl rho b (SELeApp f)
redAtLeApp SL0 (MkRedLeArr _ fn) le = fn le
redAtLeApp SL1 (R1Base (WfSTLeArr wfb) (MkRedLeArr _ fn)) le = R1Base wfb (fn le)
redAtLeApp SL1 (R1LeArr _ fn) le = fn le

-- | Construct a function witness at 'SLevel'.
mkRedAtArr ::
    forall sig rho a b e.
    foreach (lvl :: SLevel) ->
    WfSTy sig Zero SL0 a ->
    SNormalizes e ->
    (foreach (x :: SExpr) -> Red0 sig a rho x -> RedAt sig lvl rho b (SEApp e x)) ->
    RedAt sig lvl rho (STArr a b) e
mkRedAtArr SL0 _ norm fn = MkRedArr norm fn
mkRedAtArr SL1 wfa norm fn = R1Arr wfa norm fn

-- | Construct a universal size witness at 'SLevel'.
mkRedAtAllSize ::
    forall sig rho b e.
    foreach (lvl :: SLevel) ->
    SNormalizes e ->
    (foreach (m :: Nat) -> RedAt sig lvl (m : rho) b (SESApp e)) ->
    RedAt sig lvl rho (STAllSize b) e
mkRedAtAllSize SL0 norm fn = MkRedAllSize norm fn
mkRedAtAllSize SL1 norm fn = R1AllSize norm fn

-- | Construct a strict size-order witness at 'SLevel'.
mkRedAtLtArr ::
    forall sig rho i s b e.
    foreach (lvl :: SLevel) ->
    SNormalizes e ->
    (NatInfLT (evalSize rho i) (evalExtSize rho s) -> RedAt sig lvl rho b (SELtApp e)) ->
    RedAt sig lvl rho (STLtArr i s b) e
mkRedAtLtArr SL0 norm fn = MkRedLtArr norm fn
mkRedAtLtArr SL1 norm fn = R1LtArr norm fn

-- | Construct a non-strict size-order witness at 'SLevel'.
mkRedAtLeArr ::
    forall sig rho s1 s2 b e.
    foreach (lvl :: SLevel) ->
    SNormalizes e ->
    (NatInfLE (evalExtSize rho s1) (evalExtSize rho s2) -> RedAt sig lvl rho b (SELeApp e)) ->
    RedAt sig lvl rho (STLeArr s1 s2 b) e
mkRedAtLeArr SL0 norm fn = MkRedLeArr norm fn
mkRedAtLeArr SL1 norm fn = R1LeArr norm fn

--------------------------------------------------------------------------------
-- Section 4: Type-level shift/subst lemmas, DeclBoundSTy, and SizeSub soundness
--------------------------------------------------------------------------------

-- | Lift 'LE' past one 'Succ' when building @LTNat@.
ltNeq :: LTNat a b -> eqNat b a :~: False
ltNeq (LESucc LEZero) = Refl
ltNeq (LESucc (LESucc p)) = ltNeq (LESucc p)

-- | Reflexivity of boolean 'eqNat'.
eqNatRefl :: foreach (n :: Nat) -> eqNat n n :~: True
eqNatRefl Zero = Refl
eqNatRefl (Succ n) = eqNatRefl n

-- | A non-recursive 'PosSTy' below @bound@ never mentions @bound@.
posNoSelf :: PosSTy sig bound sizeDepth arity t -> mentionsDecl bound t :~: False
posNoSelf (PSTVar _) = Refl
posNoSelf PSTUnit = Refl
posNoSelf PSTBool = Refl
posNoSelf PSTNat = Refl
posNoSelf (PSTProd pa pb) = case posNoSelf pa of
    Refl -> case posNoSelf pb of Refl -> Refl
posNoSelf (PSTArr pa pb) = case posNoSelf pa of
    Refl -> case posNoSelf pb of Refl -> Refl
posNoSelf (PSTList _ pa) = posNoSelf pa
posNoSelf (PSTMu lt _ _ _ pas) = case ltNeq lt of
    Refl -> posNoSelfList pas
posNoSelf (PSTNu lt _ _ _ pas) = case ltNeq lt of
    Refl -> posNoSelfList pas

-- | Pointwise 'posNoSelf' on payload lists.
posNoSelfList :: PosSTys sig bound sizeDepth arity ts -> mentionsDeclList bound ts :~: False
posNoSelfList PSTsNil = Refl
posNoSelfList (PSTsCons p ps) = case posNoSelf p of
    Refl -> posNoSelfList ps

-- | 'lookupDeclCons' agrees with 'Lookup' in @sig@.
lookupDeclConsEq :: Lookup sig d (MkSDecl kind arity cons) -> lookupDeclCons sig d :~: cons
lookupDeclConsEq LHere = Refl
lookupDeclConsEq (LThere l) = lookupDeclConsEq l

-- | Shift-commutation on 'Nat' variables: for @i <= c@.
shiftShiftVar :: LE i c -> foreach (x :: Nat) -> shiftVar (Succ c) (shiftVar i x) :~: shiftVar i (shiftVar c x)
shiftShiftVar LEZero Zero = Refl
shiftShiftVar LEZero (Succ _) = Refl
shiftShiftVar (LESucc _) Zero = Refl
shiftShiftVar (LESucc le) (Succ x) = case shiftShiftVar le x of Refl -> Refl

-- | Shift-commutation on 'SizeExpr': for @i <= c@.
shiftShiftSize :: forall i c. LE i c -> foreach (s :: SizeExpr) -> shiftSize (Succ c) (shiftSize i s) :~: shiftSize i (shiftSize c s)
shiftShiftSize le (SVar x) = case shiftShiftVar le x of Refl -> Refl
shiftShiftSize _ Size0 = Refl
shiftShiftSize le (SizeUp s) = case shiftShiftSize le s of Refl -> Refl
shiftShiftSize le (SizeMax a b) = case shiftShiftSize le a of
    Refl -> case shiftShiftSize le b of Refl -> Refl

-- | Shift-commutation on 'ExtSizeExpr': for @i <= c@.
shiftShiftExtSize :: LE i c -> foreach (s :: ExtSizeExpr) -> shiftExtSize (Succ c) (shiftExtSize i s) :~: shiftExtSize i (shiftExtSize c s)
shiftShiftExtSize le (EFin s) = case shiftShiftSize le s of Refl -> Refl
shiftShiftExtSize _ EInfty = Refl

-- | Shift-commutation on 'STy': for @i <= c@.
shiftShiftSTySize :: LE i c -> foreach (t :: STy) -> shiftSTySize (Succ c) (shiftSTySize i t) :~: shiftSTySize i (shiftSTySize c t)
shiftShiftSTySize _ (STVar _) = Refl
shiftShiftSTySize _ STUnit = Refl
shiftShiftSTySize _ STBool = Refl
shiftShiftSTySize _ STNat = Refl
shiftShiftSTySize le (STProd a b) = case shiftShiftSTySize le a of
    Refl -> case shiftShiftSTySize le b of Refl -> Refl
shiftShiftSTySize le (STArr a b) = case shiftShiftSTySize le a of
    Refl -> case shiftShiftSTySize le b of Refl -> Refl
shiftShiftSTySize le (STAllSize b) = case shiftShiftSTySize (LESucc le) b of Refl -> Refl
shiftShiftSTySize le (STLtArr i s b) = case shiftShiftSize le i of
    Refl -> case shiftShiftExtSize le s of
        Refl -> case shiftShiftSTySize le b of Refl -> Refl
shiftShiftSTySize le (STLeArr s1 s2 b) = case shiftShiftExtSize le s1 of
    Refl -> case shiftShiftExtSize le s2 of
        Refl -> case shiftShiftSTySize le b of Refl -> Refl
shiftShiftSTySize le (STDelayed s b) = case shiftShiftExtSize le s of
    Refl -> case shiftShiftSTySize (LESucc le) b of Refl -> Refl
shiftShiftSTySize le (STList s a) = case shiftShiftExtSize le s of
    Refl -> case shiftShiftSTySize le a of Refl -> Refl
shiftShiftSTySize le (STMu _ s as) = case shiftShiftExtSize le s of
    Refl -> case shiftShiftSTysSize le as of Refl -> Refl
shiftShiftSTySize le (STNu _ s as) = case shiftShiftExtSize le s of
    Refl -> case shiftShiftSTysSize le as of Refl -> Refl
shiftShiftSTySize le (STAllType b) = case shiftShiftSTySize le b of Refl -> Refl

-- | Pointwise 'shiftShiftSTySize'.
shiftShiftSTysSize :: forall i c. LE i c -> foreach (ts :: List STy) -> shiftSTysSize (Succ c) (shiftSTysSize i ts) :~: shiftSTysSize i (shiftSTysSize c ts)
shiftShiftSTysSize _ [] = Refl
shiftShiftSTysSize le (t : ts) = case shiftShiftSTySize le t of
    Refl -> case shiftShiftSTysSize le ts of Refl -> Refl

-- | Shift-subst commutation on 'SizeExpr': for @i <= c@.
shiftSubstSize ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: SizeExpr) (s :: SizeExpr) ->
    substSize (Succ c) (shiftSize i r) (shiftSize i s) :~: shiftSize i (substSize c r s)
shiftSubstSize i c le r (SVar x) = case tri x c of
    TriLt lt -> case thickLt c x lt of
        Refl -> case dich i x of
            DichLe leIX -> case shiftVarGe i x leIX of
                Refl -> case thickLt (Succ c) (Succ x) (LESucc lt) of Refl -> Refl
            DichGt gtIX -> case shiftVarLt i x gtIX of
                Refl -> case thickLt (Succ c) x (leSuccR lt) of Refl -> Refl
    TriEq Refl -> case thickEq c of
        Refl -> case shiftVarGe i c le of
            Refl -> case thickEq (Succ c) of Refl -> Refl
    TriGt k Refl leCK -> case thickGt c k leCK of
        Refl -> case shiftVarGe i (Succ k) (leSuccR (leTrans le leCK)) of
            Refl -> case thickGt (Succ c) (Succ k) (LESucc leCK) of
                Refl -> case shiftVarGe i k (leTrans le leCK) of Refl -> Refl
shiftSubstSize _ _ _ _ Size0 = Refl
shiftSubstSize i c le r (SizeUp s) = case shiftSubstSize i c le r s of Refl -> Refl
shiftSubstSize i c le r (SizeMax a b) = case shiftSubstSize i c le r a of
    Refl -> case shiftSubstSize i c le r b of Refl -> Refl

-- | Shift-subst commutation on 'ExtSizeExpr': for @i <= c@.
shiftSubstExtSize ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: SizeExpr) (s :: ExtSizeExpr) ->
    substExtSize (Succ c) (shiftSize i r) (shiftExtSize i s) :~: shiftExtSize i (substExtSize c r s)
shiftSubstExtSize i c le r (EFin s) = case shiftSubstSize i c le r s of Refl -> Refl
shiftSubstExtSize _ _ _ _ EInfty = Refl

-- | Shift-subst commutation on 'STy': for @i <= c@.
shiftSubstSTySize ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: SizeExpr) (t :: STy) ->
    substSTySize (Succ c) (shiftSize i r) (shiftSTySize i t) :~: shiftSTySize i (substSTySize c r t)
shiftSubstSTySize _ _ _ _ (STVar _) = Refl
shiftSubstSTySize _ _ _ _ STUnit = Refl
shiftSubstSTySize _ _ _ _ STBool = Refl
shiftSubstSTySize _ _ _ _ STNat = Refl
shiftSubstSTySize i c le r (STProd a b) = case shiftSubstSTySize i c le r a of
    Refl -> case shiftSubstSTySize i c le r b of Refl -> Refl
shiftSubstSTySize i c le r (STArr a b) = case shiftSubstSTySize i c le r a of
    Refl -> case shiftSubstSTySize i c le r b of Refl -> Refl
shiftSubstSTySize i c le r (STAllSize b) =
    case shiftShiftSize @Zero @i LEZero r of
        Refl -> case shiftSubstSTySize (Succ i) (Succ c) (LESucc le) (shiftSize Zero r) b of Refl -> Refl
shiftSubstSTySize i c le r (STLtArr a s b) = case shiftSubstSize i c le r a of
    Refl -> case shiftSubstExtSize i c le r s of
        Refl -> case shiftSubstSTySize i c le r b of Refl -> Refl
shiftSubstSTySize i c le r (STLeArr s1 s2 b) = case shiftSubstExtSize i c le r s1 of
    Refl -> case shiftSubstExtSize i c le r s2 of
        Refl -> case shiftSubstSTySize i c le r b of Refl -> Refl
shiftSubstSTySize i c le r (STDelayed s b) = case shiftSubstExtSize i c le r s of
    Refl -> case shiftShiftSize @Zero @i LEZero r of
        Refl -> case shiftSubstSTySize (Succ i) (Succ c) (LESucc le) (shiftSize Zero r) b of Refl -> Refl
shiftSubstSTySize i c le r (STList s a) = case shiftSubstExtSize i c le r s of
    Refl -> case shiftSubstSTySize i c le r a of Refl -> Refl
shiftSubstSTySize i c le r (STMu _ s as) = case shiftSubstExtSize i c le r s of
    Refl -> case shiftSubstSTysSize i c le r as of Refl -> Refl
shiftSubstSTySize i c le r (STNu _ s as) = case shiftSubstExtSize i c le r s of
    Refl -> case shiftSubstSTysSize i c le r as of Refl -> Refl
shiftSubstSTySize i c le r (STAllType b) = case shiftSubstSTySize i c le r b of Refl -> Refl

-- | Pointwise 'shiftSubstSTySize'.
shiftSubstSTysSize ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: SizeExpr) (ts :: List STy) ->
    substSTysSize (Succ c) (shiftSize i r) (shiftSTysSize i ts) :~: shiftSTysSize i (substSTysSize c r ts)
shiftSubstSTysSize _ _ _ _ [] = Refl
shiftSubstSTysSize i c le r (t : ts) = case shiftSubstSTySize i c le r t of
    Refl -> case shiftSubstSTysSize i c le r ts of Refl -> Refl

-- | Subst-shift cancellation on 'SizeExpr'.
substShiftSize :: foreach (c :: Nat) (r :: SizeExpr) (s :: SizeExpr) -> substSize c r (shiftSize c s) :~: s
substShiftSize c _ (SVar x) = case thickShiftVar c x of Refl -> Refl
substShiftSize _ _ Size0 = Refl
substShiftSize c r (SizeUp s) = case substShiftSize c r s of Refl -> Refl
substShiftSize c r (SizeMax a b) = case substShiftSize c r a of
    Refl -> case substShiftSize c r b of Refl -> Refl

-- | Subst-shift cancellation on 'ExtSizeExpr'.
substShiftExtSize :: foreach (c :: Nat) (r :: SizeExpr) (s :: ExtSizeExpr) -> substExtSize c r (shiftExtSize c s) :~: s
substShiftExtSize c r (EFin s) = case substShiftSize c r s of Refl -> Refl
substShiftExtSize _ _ EInfty = Refl

-- | Subst-shift cancellation on 'STy'.
substShiftSTySize :: foreach (c :: Nat) (r :: SizeExpr) (t :: STy) -> substSTySize c r (shiftSTySize c t) :~: t
substShiftSTySize _ _ (STVar _) = Refl
substShiftSTySize _ _ STUnit = Refl
substShiftSTySize _ _ STBool = Refl
substShiftSTySize _ _ STNat = Refl
substShiftSTySize c r (STProd a b) = case substShiftSTySize c r a of
    Refl -> case substShiftSTySize c r b of Refl -> Refl
substShiftSTySize c r (STArr a b) = case substShiftSTySize c r a of
    Refl -> case substShiftSTySize c r b of Refl -> Refl
substShiftSTySize c r (STAllSize b) = case substShiftSTySize (Succ c) (shiftSize Zero r) b of Refl -> Refl
substShiftSTySize c r (STLtArr i s b) = case substShiftSize c r i of
    Refl -> case substShiftExtSize c r s of
        Refl -> case substShiftSTySize c r b of Refl -> Refl
substShiftSTySize c r (STLeArr s1 s2 b) = case substShiftExtSize c r s1 of
    Refl -> case substShiftExtSize c r s2 of
        Refl -> case substShiftSTySize c r b of Refl -> Refl
substShiftSTySize c r (STDelayed s b) = case substShiftExtSize c r s of
    Refl -> case substShiftSTySize (Succ c) (shiftSize Zero r) b of Refl -> Refl
substShiftSTySize c r (STList s a) = case substShiftExtSize c r s of
    Refl -> case substShiftSTySize c r a of Refl -> Refl
substShiftSTySize c r (STMu _ s as) = case substShiftExtSize c r s of
    Refl -> case substShiftSTysSize c r as of Refl -> Refl
substShiftSTySize c r (STNu _ s as) = case substShiftExtSize c r s of
    Refl -> case substShiftSTysSize c r as of Refl -> Refl
substShiftSTySize c r (STAllType b) = case substShiftSTySize c r b of Refl -> Refl

-- | Pointwise 'substShiftSTySize'.
substShiftSTysSize :: foreach (c :: Nat) (r :: SizeExpr) (ts :: List STy) -> substSTysSize c r (shiftSTysSize c ts) :~: ts
substShiftSTysSize _ _ [] = Refl
substShiftSTysSize c r (t : ts) = case substShiftSTySize c r t of
    Refl -> case substShiftSTysSize c r ts of Refl -> Refl

-- | Closed 'FieldSizeOk Zero' is invariant under shifting and substituting sizes.
fieldSizeZeroShift :: foreach (c :: Nat) -> FieldSizeOk Zero s -> shiftExtSize c s :~: s
fieldSizeZeroShift _ FSZero = Refl
fieldSizeZeroShift _ FSInfty = Refl
fieldSizeZeroShift _ (FSVar lt) = case notLtZero lt of {}

fieldSizeZeroSubst :: foreach (c :: Nat) (r :: SizeExpr) -> FieldSizeOk Zero s -> substExtSize c r s :~: s
fieldSizeZeroSubst _ _ FSZero = Refl
fieldSizeZeroSubst _ _ FSInfty = Refl
fieldSizeZeroSubst _ _ (FSVar lt) = case notLtZero lt of {}

-- | A closed 'PosSTy sig d Zero Zero' is untouched by 'instSTyParams'.
posZeroNoArgs ::
    foreach (k :: Nat) (as :: List STy) (s :: ExtSizeExpr) ->
    PosSTy sig d Zero Zero f ->
    instSTyParams k as s f :~: f
posZeroNoArgs _ _ _ (PSTVar lt) = case notLtZero lt of {}
posZeroNoArgs _ _ _ PSTUnit = Refl
posZeroNoArgs _ _ _ PSTBool = Refl
posZeroNoArgs _ _ _ PSTNat = Refl
posZeroNoArgs k as s (PSTProd a b) = case posZeroNoArgs k as s a of
    Refl -> case posZeroNoArgs k as s b of Refl -> Refl
posZeroNoArgs k as s (PSTArr a b) = case posZeroNoArgs k as s a of
    Refl -> case posZeroNoArgs k as s b of Refl -> Refl
posZeroNoArgs k as s (PSTList FSZero a) = case posZeroNoArgs k as s a of Refl -> Refl
posZeroNoArgs k as s (PSTList FSInfty a) = case posZeroNoArgs k as s a of Refl -> Refl
posZeroNoArgs _ _ _ (PSTList (FSVar lt) _) = case notLtZero lt of {}
posZeroNoArgs k as s (PSTMu _ _ FSZero _ xs) = case posZeroNoArgsList k as s xs of Refl -> Refl
posZeroNoArgs k as s (PSTMu _ _ FSInfty _ xs) = case posZeroNoArgsList k as s xs of Refl -> Refl
posZeroNoArgs _ _ _ (PSTMu _ _ (FSVar lt) _ _) = case notLtZero lt of {}
posZeroNoArgs k as s (PSTNu _ _ FSZero _ xs) = case posZeroNoArgsList k as s xs of Refl -> Refl
posZeroNoArgs k as s (PSTNu _ _ FSInfty _ xs) = case posZeroNoArgsList k as s xs of Refl -> Refl
posZeroNoArgs _ _ _ (PSTNu _ _ (FSVar lt) _ _) = case notLtZero lt of {}

-- | Pointwise 'posZeroNoArgs'.
posZeroNoArgsList ::
    foreach (k :: Nat) (as :: List STy) (s :: ExtSizeExpr) ->
    PosSTys sig d Zero Zero fs ->
    instSTysParams k as s fs :~: fs
posZeroNoArgsList _ _ _ PSTsNil = Refl
posZeroNoArgsList k as s (PSTsCons f fs) = case posZeroNoArgs k as s f of
    Refl -> case posZeroNoArgsList k as s fs of Refl -> Refl

-- | A closed 'PosSTy sig d Zero Zero' is invariant under 'shiftSTySize c'.
posZeroShiftSize :: foreach (c :: Nat) -> PosSTy sig d Zero Zero f -> shiftSTySize c f :~: f
posZeroShiftSize _ (PSTVar lt) = case notLtZero lt of {}
posZeroShiftSize _ PSTUnit = Refl
posZeroShiftSize _ PSTBool = Refl
posZeroShiftSize _ PSTNat = Refl
posZeroShiftSize c (PSTProd a b) = case posZeroShiftSize c a of
    Refl -> case posZeroShiftSize c b of Refl -> Refl
posZeroShiftSize c (PSTArr a b) = case posZeroShiftSize c a of
    Refl -> case posZeroShiftSize c b of Refl -> Refl
posZeroShiftSize c (PSTList fs a) = case fieldSizeZeroShift c fs of
    Refl -> case posZeroShiftSize c a of Refl -> Refl
posZeroShiftSize c (PSTMu _ _ fs _ xs) = case fieldSizeZeroShift c fs of
    Refl -> case posZeroShiftSizeList c xs of Refl -> Refl
posZeroShiftSize c (PSTNu _ _ fs _ xs) = case fieldSizeZeroShift c fs of
    Refl -> case posZeroShiftSizeList c xs of Refl -> Refl

-- | Pointwise 'posZeroShiftSize'.
posZeroShiftSizeList :: foreach (c :: Nat) -> PosSTys sig d Zero Zero fs -> shiftSTysSize c fs :~: fs
posZeroShiftSizeList _ PSTsNil = Refl
posZeroShiftSizeList c (PSTsCons f fs) = case posZeroShiftSize c f of
    Refl -> case posZeroShiftSizeList c fs of Refl -> Refl

-- | A closed 'PosSTy sig d Zero Zero' is invariant under 'substSTySize c r'.
posZeroSubstSize :: foreach (c :: Nat) (r :: SizeExpr) -> PosSTy sig d Zero Zero f -> substSTySize c r f :~: f
posZeroSubstSize _ _ (PSTVar lt) = case notLtZero lt of {}
posZeroSubstSize _ _ PSTUnit = Refl
posZeroSubstSize _ _ PSTBool = Refl
posZeroSubstSize _ _ PSTNat = Refl
posZeroSubstSize c r (PSTProd a b) = case posZeroSubstSize c r a of
    Refl -> case posZeroSubstSize c r b of Refl -> Refl
posZeroSubstSize c r (PSTArr a b) = case posZeroSubstSize c r a of
    Refl -> case posZeroSubstSize c r b of Refl -> Refl
posZeroSubstSize c r (PSTList fs a) = case fieldSizeZeroSubst c r fs of
    Refl -> case posZeroSubstSize c r a of Refl -> Refl
posZeroSubstSize c r (PSTMu _ _ fs _ xs) = case fieldSizeZeroSubst c r fs of
    Refl -> case posZeroSubstSizeList c r xs of Refl -> Refl
posZeroSubstSize c r (PSTNu _ _ fs _ xs) = case fieldSizeZeroSubst c r fs of
    Refl -> case posZeroSubstSizeList c r xs of Refl -> Refl

-- | Pointwise 'posZeroSubstSize'.
posZeroSubstSizeList :: foreach (c :: Nat) (r :: SizeExpr) -> PosSTys sig d Zero Zero fs -> substSTysSize c r fs :~: fs
posZeroSubstSizeList _ _ PSTsNil = Refl
posZeroSubstSizeList c r (PSTsCons f fs) = case posZeroSubstSize c r f of
    Refl -> case posZeroSubstSizeList c r fs of Refl -> Refl

--------------------------------------------------------------------------------
-- Binary-tree predicate morphisms for MuVal and NuVal
--------------------------------------------------------------------------------

-- | Predicate morphism between two inductive base-predicate trees (uniform in @root1@, @root2@).
type MuBinRel :: Bin (SizeEnv -> SExpr -> Type) -> Bin (SizeEnv -> SExpr -> Type) -> MuBinKind -> BinPath -> SizeEnv -> SizeEnv -> Type
data MuBinRel root1 root2 k p rho1 rho2 where
    MBRDeclNil :: MuBinRel root1 root2 (MKDecl []) p rho1 rho2
    MBRDeclCons ::
        MuBinRel root1 root2 (MKFields cs) (BPL p) rho1 rho2 ->
        MuBinRel root1 root2 (MKDecl rest) (BPR p) rho1 rho2 ->
        MuBinRel root1 root2 (MKDecl ((hasEx, cs) : rest)) p rho1 rho2
    MBRFieldsNil :: MuBinRel root1 root2 (MKFields []) p rho1 rho2
    MBRFieldsCons ::
        MuBinRel root1 root2 (MKField c) (BPL p) rho1 rho2 ->
        MuBinRel root1 root2 (MKFields cs) (BPR p) rho1 rho2 ->
        MuBinRel root1 root2 (MKFields (c : cs)) p rho1 rho2
    MBRBaseNoEx ::
        (forall (e :: SExpr). BinAt root1 p rho1 e -> BinAt root2 p rho2 e) ->
        MuBinRel root1 root2 (MKField MCBaseNoEx) p rho1 rho2
    MBRBaseEx ::
        (forall (e :: SExpr). foreach (m :: Nat) -> BinAt root1 p (m : rho1) e -> BinAt root2 p (m : rho2) e) ->
        MuBinRel root1 root2 (MKField MCBaseEx) p rho1 rho2
    MBRSelf :: MuBinRel root1 root2 (MKField MCSelf) p rho1 rho2
    MBRList ::
        MuBinRel root1 root2 (MKField inner) p rho1 rho2 ->
        MuBinRel root1 root2 (MKField (MCList s inner)) p rho1 rho2
    MBRProd ::
        MuBinRel root1 root2 (MKField c1) (BPL p) rho1 rho2 ->
        MuBinRel root1 root2 (MKField c2) (BPR p) rho1 rho2 ->
        MuBinRel root1 root2 (MKField (MCProd c1 c2)) p rho1 rho2
    MBRArr ::
        (forall (e :: SExpr). BinAt root2 (BPL p) rho2 e -> BinAt root1 (BPL p) rho1 e) ->
        MuBinRel root1 root2 (MKField c2) (BPR p) rho1 rho2 ->
        MuBinRel root1 root2 (MKField (MCArr c2)) p rho1 rho2

-- | Project a constructor field-list morphism from 'MuBinRel' along 'LookupPath'.
lookupMuBinRel ::
    LookupPath cons c base p (hasEx, cs) ->
    MuBinRel root1 root2 (MKDecl cons) base rho1 rho2 ->
    MuBinRel root1 root2 (MKFields cs) p rho1 rho2
lookupMuBinRel LPHere (MBRDeclCons relSub _) = relSub
lookupMuBinRel (LPThere l) (MBRDeclCons _ relRest) = lookupMuBinRel l relRest

-- | Map a finite sized list covariantly in both size and element predicate.
mapSListFin ::
    LE n1 n2 ->
    (forall (x :: SExpr). pa1 rho1 x -> pa2 rho2 x) ->
    SListValFin pa1 n1 rho1 e ->
    SListValFin pa2 n2 rho2 e
mapSListFin _ _ (SLVNil st) = SLVNil st
mapSListFin le fn (SLVCons m x xs lt st rx rxs) =
    SLVCons m x xs (ltLeTrans lt le) st (fn rx) (mapSListFin (leRefl m) fn rxs)

-- | Map an extended sized list covariantly in both extended size and element predicate.
mapSListOrd ::
    foreach (o1 :: NatInf) ->
    NatInfLE o1 o2 ->
    (forall (x :: SExpr). pa1 rho1 x -> pa2 rho2 x) ->
    SListValOrd pa1 o1 rho1 e ->
    SListValOrd pa2 o2 rho2 e
mapSListOrd (FinNat _) (NatInfLEFin le) fn (SLVFin r) = SLVFin (mapSListFin le fn r)
mapSListOrd (FinNat n) NatInfLEInfty fn (SLVFin r) = SLVInfty n (mapSListFin (leRefl n) fn r)
mapSListOrd Infty NatInfLEInfty fn (SLVInfty n r) = SLVInfty n (mapSListFin (leRefl n) fn r)

-- | Map 'InterpMu' across 'MuBinRel' and monotone size widening @n1 <= n2@.
mapInterpMu ::
    foreach (m :: Nat) (code :: MuCode) ->
    MuBinRel root1 root2 (MKDecl cons) BPHere rho1 rho2 ->
    MuBinRel root1 root2 (MKField code) p rho1 rho2 ->
    LE n1 n2 ->
    InterpMu root1 d cons n1 m p code rho1 e ->
    InterpMu root2 d cons n2 m p code rho2 e
mapInterpMu _ MCBaseNoEx _ (MBRBaseNoEx f0) _ (IMBaseNoEx r) = IMBaseNoEx (f0 r)
mapInterpMu m MCBaseEx _ (MBRBaseEx f1) _ (IMBaseEx r) = IMBaseEx (f1 m r)
mapInterpMu m MCSelf rootRel MBRSelf le (IMSelf lt rec) =
    IMSelf (ltLeTrans lt le) (mapMuValFin rootRel (leRefl m) rec)
mapInterpMu m (MCList s inner) rootRel (MBRList localRel) le (IMList sl) =
    IMList (mapSListOrd (evalFieldSize1 m s) (natInfLERefl (evalFieldSize1 m s)) (mapInterpMu m inner rootRel localRel le) sl)
mapInterpMu m (MCProd c1 c2) rootRel (MBRProd rl rr) le (IMProd (MkRedProd a b st ra rb)) =
    IMProd (MkRedProd a b st (mapInterpMu m c1 rootRel rl le ra) (mapInterpMu m c2 rootRel rr le rb))
mapInterpMu m (MCArr c2) rootRel (MBRArr fDom rCod) le (IMArr norm fn) =
    IMArr norm (\x dx -> mapInterpMu m c2 rootRel rCod le (fn x (fDom dx)))

-- | Pointwise 'mapInterpMu' across constructor fields.
mapInterpMuFields ::
    foreach (m :: Nat) (codes :: List MuCode) ->
    MuBinRel root1 root2 (MKDecl cons) BPHere rho1 rho2 ->
    MuBinRel root1 root2 (MKFields codes) p rho1 rho2 ->
    LE n1 n2 ->
    InterpMuFields root1 d cons n1 m p codes rho1 es ->
    InterpMuFields root2 d cons n2 m p codes rho2 es
mapInterpMuFields _ [] _ MBRFieldsNil _ IMFsNil = IMFsNil
mapInterpMuFields m (code : codes) rootRel (MBRFieldsCons rf rfs) le (IMFsCons x xs) =
    IMFsCons (mapInterpMu m code rootRel rf le x) (mapInterpMuFields m codes rootRel rfs le xs)

-- | Map 'MuValFin' across 'MuBinRel' and monotone size widening @n1 <= n2@.
mapMuValFin ::
    MuBinRel root1 root2 (MKDecl cons) BPHere rho1 rho2 ->
    LE n1 n2 ->
    MuValFin root1 d cons n1 rho1 e ->
    MuValFin root2 d cons n2 rho2 e
mapMuValFin rootRel le (MkMuValFinNoEx c codes es lp st fs) =
    MkMuValFinNoEx c codes es lp st (mapInterpMuFields Zero codes rootRel (lookupMuBinRel lp rootRel) le fs)
mapMuValFin rootRel le (MkMuValFinEx c codes m es lp lt st fs) =
    MkMuValFinEx c codes m es lp (ltLeTrans lt le) st (mapInterpMuFields m codes rootRel (lookupMuBinRel lp rootRel) le fs)

-- | Map 'MuValOrd' across 'MuBinRel' and monotone extended-size widening @o1 <= o2@.
mapMuValOrd ::
    foreach (o1 :: NatInf) ->
    MuBinRel root1 root2 (MKDecl cons) BPHere rho1 rho2 ->
    NatInfLE o1 o2 ->
    MuValOrd root1 d cons o1 rho1 e ->
    MuValOrd root2 d cons o2 rho2 e
mapMuValOrd (FinNat _) rootRel (NatInfLEFin le) (MuFin r) = MuFin (mapMuValFin rootRel le r)
mapMuValOrd (FinNat n) rootRel NatInfLEInfty (MuFin r) = MuInfty n (mapMuValFin rootRel (leRefl n) r)
mapMuValOrd Infty rootRel NatInfLEInfty (MuInfty n r) = MuInfty n (mapMuValFin rootRel (leRefl n) r)

-- | Predicate morphism between two coinductive base-predicate trees (uniform in @root1@, @root2@).
type NuBinRel :: Bin (SizeEnv -> SExpr -> Type) -> Bin (SizeEnv -> SExpr -> Type) -> NuBinKind -> BinPath -> SizeEnv -> SizeEnv -> Type
data NuBinRel root1 root2 k p rho1 rho2 where
    NBRDeclNil :: NuBinRel root1 root2 (NKDecl []) p rho1 rho2
    NBRDeclCons ::
        NuBinRel root1 root2 (NKFields cs) (BPL p) rho1 rho2 ->
        NuBinRel root1 root2 (NKDecl rest) (BPR p) rho1 rho2 ->
        NuBinRel root1 root2 (NKDecl (cs : rest)) p rho1 rho2
    NBRFieldsNil :: NuBinRel root1 root2 (NKFields []) p rho1 rho2
    NBRFieldsCons ::
        NuBinRel root1 root2 (NKField c) (BPL p) rho1 rho2 ->
        NuBinRel root1 root2 (NKFields cs) (BPR p) rho1 rho2 ->
        NuBinRel root1 root2 (NKFields (c : cs)) p rho1 rho2
    NBRBase ::
        (forall (e :: SExpr). foreach (n1 :: Nat) (n2 :: Nat) -> LE n2 n1 -> BinAt root1 p (n1 : rho1) e -> BinAt root2 p (n2 : rho2) e) ->
        NuBinRel root1 root2 (NKField NCBase) p rho1 rho2
    NBRDelaySelf :: NuBinRel root1 root2 (NKField NCDelaySelf) p rho1 rho2
    NBRDelayArr ::
        (forall (e :: SExpr). BinAt root2 p rho2 e -> BinAt root1 p rho1 e) ->
        NuBinRel root1 root2 (NKField NCDelayArr) p rho1 rho2

-- | Project a constructor field-list morphism from 'NuBinRel' along 'LookupPath'.
lookupNuBinRel ::
    LookupPath cons c base p cs ->
    NuBinRel root1 root2 (NKDecl cons) base rho1 rho2 ->
    NuBinRel root1 root2 (NKFields cs) p rho1 rho2
lookupNuBinRel LPHere (NBRDeclCons relSub _) = relSub
lookupNuBinRel (LPThere l) (NBRDeclCons _ relRest) = lookupNuBinRel l relRest

-- | Fuel-bounded map of 'InterpNu' across 'NuBinRel' and antitonic size narrowing @n2 <= n1@.
mapInterpNu ::
    foreach (k :: Nat) (n1 :: Nat) (n2 :: Nat) ->
    LE n2 k ->
    LE n2 n1 ->
    NuBinRel root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuBinRel root1 root2 (NKField code) p rho1 rho2 ->
    InterpNu root1 d cons n1 p code rho1 e ->
    InterpNu root2 d cons n2 p code rho2 e
mapInterpNu _ n1 n2 _ leN _ (NBRBase fn) (INBase r) = INBase (fn n1 n2 leN r)
mapInterpNu k _ n2 leK leN rootRel NBRDelaySelf (INDelaySelf norm fn) =
    INDelaySelf
        norm
        ( \m ltMN2 ->
            case k of
                Zero -> case notLtZero (ltLeTrans ltMN2 leK) of {}
                Succ k' ->
                    mapNuValFinBound
                        k'
                        m
                        m
                        (ltSuccToLe (ltLeTrans ltMN2 leK))
                        (leRefl m)
                        rootRel
                        (fn m (ltLeTrans ltMN2 leN))
        )
mapInterpNu k _ n2 leK leN rootRel (NBRDelayArr fDom) (INDelayArr norm fn) =
    INDelayArr
        norm
        ( \m ltMN2 ->
            case k of
                Zero -> case notLtZero (ltLeTrans ltMN2 leK) of {}
                Succ k' -> case fn m (ltLeTrans ltMN2 leN) of
                    MkRedArr normF fnArr ->
                        MkRedArr
                            normF
                            ( \x dx ->
                                mapNuValFinBound
                                    k'
                                    m
                                    m
                                    (ltSuccToLe (ltLeTrans ltMN2 leK))
                                    (leRefl m)
                                    rootRel
                                    (fnArr x (fDom dx))
                            )
        )

-- | Pointwise 'mapInterpNu' across constructor fields.
mapInterpNuFields ::
    foreach (k :: Nat) (n1 :: Nat) (n2 :: Nat) ->
    LE n2 k ->
    LE n2 n1 ->
    NuBinRel root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuBinRel root1 root2 (NKFields codes) p rho1 rho2 ->
    InterpNuFields root1 d cons n1 p codes rho1 es ->
    InterpNuFields root2 d cons n2 p codes rho2 es
mapInterpNuFields _ _ _ _ _ _ NBRFieldsNil INFsNil = INFsNil
mapInterpNuFields k n1 n2 leK leN rootRel (NBRFieldsCons rf rfs) (INFsCons x xs) =
    INFsCons
        (mapInterpNu k n1 n2 leK leN rootRel rf x)
        (mapInterpNuFields k n1 n2 leK leN rootRel rfs xs)

-- | Fuel-bounded map of 'NuValFin' across 'NuBinRel' and antitonic size narrowing @n2 <= n1@.
mapNuValFinBound ::
    foreach (k :: Nat) (n1 :: Nat) (n2 :: Nat) ->
    LE n2 k ->
    LE n2 n1 ->
    NuBinRel root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuValFin root1 d cons n1 rho1 e ->
    NuValFin root2 d cons n2 rho2 e
mapNuValFinBound k n1 n2 leK leN rootRel (MkNuValFin c codes es lp st fs) =
    MkNuValFin c codes es lp st (mapInterpNuFields k n1 n2 leK leN rootRel (lookupNuBinRel lp rootRel) fs)

-- | Map 'NuValFin' across 'NuBinRel' and antitonic size narrowing @n2 <= n1@.
mapNuValFin ::
    foreach (n1 :: Nat) (n2 :: Nat) ->
    LE n2 n1 ->
    NuBinRel root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuValFin root1 d cons n1 rho1 e ->
    NuValFin root2 d cons n2 rho2 e
mapNuValFin n1 n2 leN rootRel r = mapNuValFinBound n2 n1 n2 (leRefl n2) leN rootRel r

-- | Map 'NuValOrd' across 'NuBinRel' and antitonic extended-size narrowing @o2 <= o1@.
mapNuValOrd ::
    foreach (o1 :: NatInf) (o2 :: NatInf) ->
    NatInfLE o2 o1 ->
    NuBinRel root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuValOrd root1 d cons o1 rho1 e ->
    NuValOrd root2 d cons o2 rho2 e
mapNuValOrd (FinNat n1) (FinNat n2) (NatInfLEFin le) rootRel (NuFin r) = NuFin (mapNuValFin n1 n2 le rootRel r)
mapNuValOrd Infty (FinNat n2) NatInfLEInfty rootRel (NuInfty fn) = NuFin (mapNuValFin n2 n2 (leRefl n2) rootRel (fn n2))
mapNuValOrd Infty Infty NatInfLEInfty rootRel (NuInfty fn) = NuInfty (\n -> mapNuValFin n n (leRefl n) rootRel (fn n))

--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- Unified prefix-polymorphic PayloadRel and structural PosSTy transport
--------------------------------------------------------------------------------

-- | Length of a 'SizeEnv'.
lenEnv :: SizeEnv -> Nat
lenEnv [] = Zero
lenEnv (_ : rest) = Succ (lenEnv rest)

-- | Prepend a prefix 'SizeEnv' to a base 'SizeEnv'.
appendEnv :: SizeEnv -> SizeEnv -> SizeEnv
appendEnv [] rho = rho
appendEnv (m : pre) rho = m : appendEnv pre rho

-- | Repeated zero-cutoff size shifting on 'SizeExpr'.
shiftSizeN :: Nat -> SizeExpr -> SizeExpr
shiftSizeN Zero s = s
shiftSizeN (Succ k) s = shiftSize Zero (shiftSizeN k s)

-- | Repeated zero-cutoff size shifting on 'ExtSizeExpr'.
shiftExtSizeN :: Nat -> ExtSizeExpr -> ExtSizeExpr
shiftExtSizeN Zero s = s
shiftExtSizeN (Succ k) s = shiftExtSize Zero (shiftExtSizeN k s)

-- | Repeated zero-cutoff size shifting on 'STy'.
shiftSTySizeN :: Nat -> STy -> STy
shiftSTySizeN Zero t = t
shiftSTySizeN (Succ k) t = shiftSTySize Zero (shiftSTySizeN k t)

-- | Repeated zero-cutoff size shifting on 'List STy'.
shiftSTysSizeN :: Nat -> List STy -> List STy
shiftSTysSizeN Zero ts = ts
shiftSTysSizeN (Succ k) ts = shiftSTysSize Zero (shiftSTysSizeN k ts)

-- | Shifting an empty type list @k@ times yields @[]@.
shiftSTysSizeNNil :: foreach (k :: Nat) -> shiftSTysSizeN k [] :~: []
shiftSTysSizeNNil Zero = Refl
shiftSTysSizeNNil (Succ k) = case shiftSTysSizeNNil k of Refl -> Refl

-- | Local Peano addition on 'Nat'.
plusN :: Nat -> Nat -> Nat
plusN Zero n = n
plusN (Succ m) n = Succ (plusN m n)

-- | @lenEnv (appendEnv pre1 pre2) :~: plusN (lenEnv pre1) (lenEnv pre2)@.
lenAppendEnv :: foreach (pre1 :: SizeEnv) (pre2 :: SizeEnv) -> lenEnv (appendEnv pre1 pre2) :~: plusN (lenEnv pre1) (lenEnv pre2)
lenAppendEnv [] _ = Refl
lenAppendEnv (_ : pre1) pre2 = case lenAppendEnv pre1 pre2 of Refl -> Refl

-- | Associativity of 'appendEnv'.
appendEnvAssoc :: foreach (a :: SizeEnv) (b :: SizeEnv) (c :: SizeEnv) -> appendEnv (appendEnv a b) c :~: appendEnv a (appendEnv b c)
appendEnvAssoc [] _ _ = Refl
appendEnvAssoc (_ : a) b c = case appendEnvAssoc a b c of Refl -> Refl

-- | @shiftSTySizeN (plusN k1 k2) t :~: shiftSTySizeN k1 (shiftSTySizeN k2 t)@.
shiftSTySizeNPlus :: foreach (k1 :: Nat) (k2 :: Nat) (t :: STy) -> shiftSTySizeN (plusN k1 k2) t :~: shiftSTySizeN k1 (shiftSTySizeN k2 t)
shiftSTySizeNPlus Zero _ _ = Refl
shiftSTySizeNPlus (Succ k1) k2 t = case shiftSTySizeNPlus k1 k2 t of Refl -> Refl

-- | @appendEnv pre (insertNat c v rho) :~: insertNat (plusN (lenEnv pre) c) v (appendEnv pre rho)@.
appendInsertNat ::
    foreach (pre :: SizeEnv) (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    appendEnv pre (insertNat c v rho) :~: insertNat (plusN (lenEnv pre) c) v (appendEnv pre rho)
appendInsertNat [] _ _ _ = Refl
appendInsertNat (_ : pre) c v rho = case appendInsertNat pre c v rho of Refl -> Refl

-- | @shiftSTySizeN k (shiftSTySize c t) :~: shiftSTySize (plusN k c) (shiftSTySizeN k t)@.
shiftNShiftSTySize ::
    foreach (k :: Nat) (c :: Nat) (t :: STy) ->
    shiftSTySizeN k (shiftSTySize c t) :~: shiftSTySize (plusN k c) (shiftSTySizeN k t)
shiftNShiftSTySize Zero _ _ = Refl
shiftNShiftSTySize (Succ k) c t = case shiftNShiftSTySize k c t of
    Refl -> case shiftShiftSTySize @Zero @(plusN k c) LEZero (shiftSTySizeN k t) of Refl -> Refl

-- | @shiftSTySizeN k@ distributes over 'STProd', 'STArr', 'STList', 'STMu', 'STNu'.
shiftNProd :: foreach (k :: Nat) (a :: STy) (b :: STy) -> shiftSTySizeN k (STProd a b) :~: STProd (shiftSTySizeN k a) (shiftSTySizeN k b)
shiftNProd Zero _ _ = Refl
shiftNProd (Succ k) a b = case shiftNProd k a b of Refl -> Refl

shiftNArr :: foreach (k :: Nat) (a :: STy) (b :: STy) -> shiftSTySizeN k (STArr a b) :~: STArr (shiftSTySizeN k a) (shiftSTySizeN k b)
shiftNArr Zero _ _ = Refl
shiftNArr (Succ k) a b = case shiftNArr k a b of Refl -> Refl

shiftNList :: foreach (k :: Nat) (s :: ExtSizeExpr) (a :: STy) -> shiftSTySizeN k (STList s a) :~: STList (shiftExtSizeN k s) (shiftSTySizeN k a)
shiftNList Zero _ _ = Refl
shiftNList (Succ k) s a = case shiftNList k s a of Refl -> Refl

shiftNMu :: foreach (k :: Nat) (d :: Nat) (s :: ExtSizeExpr) (as :: List STy) -> shiftSTySizeN k (STMu d s as) :~: STMu d (shiftExtSizeN k s) (shiftSTysSizeN k as)
shiftNMu Zero _ _ _ = Refl
shiftNMu (Succ k) d s as = case shiftNMu k d s as of Refl -> Refl

shiftNNu :: foreach (k :: Nat) (d :: Nat) (s :: ExtSizeExpr) (as :: List STy) -> shiftSTySizeN k (STNu d s as) :~: STNu d (shiftExtSizeN k s) (shiftSTysSizeN k as)
shiftNNu Zero _ _ _ = Refl
shiftNNu (Succ k) d s as = case shiftNNu k d s as of Refl -> Refl

shiftNUnit :: foreach (k :: Nat) -> shiftSTySizeN k STUnit :~: STUnit
shiftNUnit Zero = Refl
shiftNUnit (Succ k) = case shiftNUnit k of Refl -> Refl

shiftNBool :: foreach (k :: Nat) -> shiftSTySizeN k STBool :~: STBool
shiftNBool Zero = Refl
shiftNBool (Succ k) = case shiftNBool k of Refl -> Refl

shiftNNat :: foreach (k :: Nat) -> shiftSTySizeN k STNat :~: STNat
shiftNNat Zero = Refl
shiftNNat (Succ k) = case shiftNNat k of Refl -> Refl

shiftNExtZero :: foreach (k :: Nat) -> FieldSizeOk Zero s -> shiftExtSizeN k s :~: s
shiftNExtZero Zero _ = Refl
shiftNExtZero (Succ k) fs = case shiftNExtZero k fs of
    Refl -> fieldSizeZeroShift Zero fs

-- | Evaluating @shiftExtSizeN (lenEnv pre) s@ in @appendEnv pre (m : rho)@ for @FieldSizeOk (Succ Zero) s@ yields @evalFieldSize1 m s@.
evalShiftNFieldSize1 ::
    foreach (pre :: SizeEnv) (m :: Nat) (rho :: SizeEnv) (s :: ExtSizeExpr) ->
    FieldSizeOk (Succ Zero) s ->
    evalExtSize (appendEnv pre (m : rho)) (shiftExtSizeN (lenEnv pre) s) :~: evalFieldSize1 m s
evalShiftNFieldSize1 [] _ _ (EFin Size0) FSZero = Refl
evalShiftNFieldSize1 [] _ _ EInfty FSInfty = Refl
evalShiftNFieldSize1 [] _ _ (EFin (SVar Zero)) (FSVar (LESucc LEZero)) = Refl
evalShiftNFieldSize1 [] _ _ (EFin (SVar (Succ _))) (FSVar (LESucc lt)) = case lt of {}
evalShiftNFieldSize1 (v : pre) m rho s fs =
    case evalExtSizeShift Zero v (appendEnv pre (m : rho)) (shiftExtSizeN (lenEnv pre) s) of
        Refl -> evalShiftNFieldSize1 pre m rho s fs

-- | @shiftSTySizeN k@ leaves a closed 'PosSTy sig d Zero Zero' unchanged.
shiftNPosZero :: foreach (k :: Nat) -> PosSTy sig d Zero Zero f -> shiftSTySizeN k f :~: f
shiftNPosZero Zero _ = Refl
shiftNPosZero (Succ k) pf = case shiftNPosZero k pf of
    Refl -> posZeroShiftSize Zero pf

-- | Prefix-polymorphic covariant morphism on payload argument lists.
type PayloadRel :: SSig -> List STy -> List STy -> SizeEnv -> SizeEnv -> Type
data PayloadRel sig as1 as2 rho1 rho2 where
    PRNil :: PayloadRel sig [] [] rho1 rho2
    PRCons ::
        ( forall (e :: SExpr).
          foreach (pre :: SizeEnv) ->
          Red0 sig (shiftSTySizeN (lenEnv pre) a1) (appendEnv pre rho1) e ->
          Red0 sig (shiftSTySizeN (lenEnv pre) a2) (appendEnv pre rho2) e
        ) ->
        PayloadRel sig as1 as2 rho1 rho2 ->
        PayloadRel sig (a1 : as1) (a2 : as2) rho1 rho2

-- | Look up a payload entry from 'PayloadRel' at prefix @pre@.
lookupPayloadRel ::
    LTNat x arity ->
    lenSTys as1 :~: arity ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (pre :: SizeEnv) ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (instSTyParams Zero as1 (EFin Size0) (STVar x))) (appendEnv pre rho1) e ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (instSTyParams Zero as2 (EFin Size0) (STVar x))) (appendEnv pre rho2) e
lookupPayloadRel (LESucc LEZero) Refl (PRCons fn _) pre r = fn pre r
lookupPayloadRel (LESucc (LESucc lt)) Refl (PRCons _ rest) pre r = lookupPayloadRel (LESucc lt) Refl rest pre r

-- | Look up a payload entry shifted under @m : appendEnv pre rho@ from 'PayloadRel'.
lookupPayloadRel1 ::
    foreach (as1 :: List STy) (as2 :: List STy) (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    LTNat x arity ->
    lenSTys as1 :~: arity ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (pre :: SizeEnv) (m :: Nat) ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (SubstPayloadUnder1 as1 (STVar x))) (appendEnv pre (m : rho1)) e ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (SubstPayloadUnder1 as2 (STVar x))) (appendEnv pre (m : rho2)) e
lookupPayloadRel1 (a1 : _) (a2 : _) rho1 rho2 (LESucc LEZero) Refl (PRCons fn _) pre m r =
    case appendEnvAssoc pre [m] rho1 of
        Refl -> case appendEnvAssoc pre [m] rho2 of
            Refl -> case lenAppendEnv pre [m] of
                Refl -> case shiftSTySizeNPlus (lenEnv pre) (Succ Zero) a1 of
                    Refl -> case shiftSTySizeNPlus (lenEnv pre) (Succ Zero) a2 of
                        Refl -> fn (appendEnv pre [m]) r
lookupPayloadRel1 (_ : as1) (_ : as2) rho1 rho2 (LESucc (LESucc lt)) Refl (PRCons _ rest) pre m r =
    lookupPayloadRel1 as1 as2 rho1 rho2 (LESucc lt) Refl rest pre m r

--------------------------------------------------------------------------------
-- Layer A: Fixed-ordinal PosSTy transport, shift/subst invariance, and payload subtyping
--------------------------------------------------------------------------------

-- | Equal-size coinductive base-predicate tree morphism (uniform in @root1@, @root2@).
type NuBinRelEq :: Bin (SizeEnv -> SExpr -> Type) -> Bin (SizeEnv -> SExpr -> Type) -> NuBinKind -> BinPath -> SizeEnv -> SizeEnv -> Type
data NuBinRelEq root1 root2 k p rho1 rho2 where
    NBREqDeclNil :: NuBinRelEq root1 root2 (NKDecl []) p rho1 rho2
    NBREqDeclCons ::
        NuBinRelEq root1 root2 (NKFields cs) (BPL p) rho1 rho2 ->
        NuBinRelEq root1 root2 (NKDecl rest) (BPR p) rho1 rho2 ->
        NuBinRelEq root1 root2 (NKDecl (cs : rest)) p rho1 rho2
    NBREqFieldsNil :: NuBinRelEq root1 root2 (NKFields []) p rho1 rho2
    NBREqFieldsCons ::
        NuBinRelEq root1 root2 (NKField c) (BPL p) rho1 rho2 ->
        NuBinRelEq root1 root2 (NKFields cs) (BPR p) rho1 rho2 ->
        NuBinRelEq root1 root2 (NKFields (c : cs)) p rho1 rho2
    NBREqBase ::
        (forall (e :: SExpr). foreach (n :: Nat) -> BinAt root1 p (n : rho1) e -> BinAt root2 p (n : rho2) e) ->
        NuBinRelEq root1 root2 (NKField NCBase) p rho1 rho2
    NBREqDelaySelf :: NuBinRelEq root1 root2 (NKField NCDelaySelf) p rho1 rho2
    NBREqDelayArr ::
        (forall (e :: SExpr). BinAt root2 p rho2 e -> BinAt root1 p rho1 e) ->
        NuBinRelEq root1 root2 (NKField NCDelayArr) p rho1 rho2

-- | Project a constructor field-list morphism from 'NuBinRelEq' along 'LookupPath'.
lookupNuBinRelEq ::
    LookupPath cons c base p cs ->
    NuBinRelEq root1 root2 (NKDecl cons) base rho1 rho2 ->
    NuBinRelEq root1 root2 (NKFields cs) p rho1 rho2
lookupNuBinRelEq LPHere (NBREqDeclCons relSub _) = relSub
lookupNuBinRelEq (LPThere l) (NBREqDeclCons _ relRest) = lookupNuBinRelEq l relRest

-- | Fuel-bounded equal-size map of 'InterpNu' across 'NuBinRelEq'.
mapInterpNuEq ::
    foreach (k :: Nat) (n :: Nat) ->
    LE n k ->
    NuBinRelEq root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuBinRelEq root1 root2 (NKField code) p rho1 rho2 ->
    InterpNu root1 d cons n p code rho1 e ->
    InterpNu root2 d cons n p code rho2 e
mapInterpNuEq _ n _ _ (NBREqBase fn) (INBase r) = INBase (fn n r)
mapInterpNuEq k _ leK rootRel NBREqDelaySelf (INDelaySelf norm fn) =
    INDelaySelf
        norm
        ( \m ltMN ->
            case k of
                Zero -> case notLtZero (ltLeTrans ltMN leK) of {}
                Succ k' ->
                    mapNuValFinEqBound
                        k'
                        m
                        (ltSuccToLe (ltLeTrans ltMN leK))
                        rootRel
                        (fn m ltMN)
        )
mapInterpNuEq k _ leK rootRel (NBREqDelayArr fDom) (INDelayArr norm fn) =
    INDelayArr
        norm
        ( \m ltMN ->
            case k of
                Zero -> case notLtZero (ltLeTrans ltMN leK) of {}
                Succ k' -> case fn m ltMN of
                    MkRedArr normF fnArr ->
                        MkRedArr
                            normF
                            ( \x dx ->
                                mapNuValFinEqBound
                                    k'
                                    m
                                    (ltSuccToLe (ltLeTrans ltMN leK))
                                    rootRel
                                    (fnArr x (fDom dx))
                            )
        )

-- | Pointwise 'mapInterpNuEq'.
mapInterpNuFieldsEq ::
    foreach (k :: Nat) (n :: Nat) ->
    LE n k ->
    NuBinRelEq root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuBinRelEq root1 root2 (NKFields codes) p rho1 rho2 ->
    InterpNuFields root1 d cons n p codes rho1 es ->
    InterpNuFields root2 d cons n p codes rho2 es
mapInterpNuFieldsEq _ _ _ _ NBREqFieldsNil INFsNil = INFsNil
mapInterpNuFieldsEq k n leK rootRel (NBREqFieldsCons rf rfs) (INFsCons x xs) =
    INFsCons
        (mapInterpNuEq k n leK rootRel rf x)
        (mapInterpNuFieldsEq k n leK rootRel rfs xs)

-- | Fuel-bounded equal-size map of 'NuValFin' across 'NuBinRelEq'.
mapNuValFinEqBound ::
    foreach (k :: Nat) (n :: Nat) ->
    LE n k ->
    NuBinRelEq root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuValFin root1 d cons n rho1 e ->
    NuValFin root2 d cons n rho2 e
mapNuValFinEqBound k n leK rootRel (MkNuValFin c codes es lp st fs) =
    MkNuValFin c codes es lp st (mapInterpNuFieldsEq k n leK rootRel (lookupNuBinRelEq lp rootRel) fs)

-- | Equal-size map of 'NuValOrd' across 'NuBinRelEq'.
mapNuValOrdEq ::
    foreach (o :: NatInf) ->
    NuBinRelEq root1 root2 (NKDecl cons) BPHere rho1 rho2 ->
    NuValOrd root1 d cons o rho1 e ->
    NuValOrd root2 d cons o rho2 e
mapNuValOrdEq (FinNat n) rootRel (NuFin r) = NuFin (mapNuValFinEqBound n n (leRefl n) rootRel r)
mapNuValOrdEq Infty rootRel (NuInfty fn) = NuInfty (\n -> mapNuValFinEqBound n n (leRefl n) rootRel (fn n))

-- | Depth-0 'FieldSizeOk Zero' evaluates identically in any two environments.
evalFieldSize0Eq ::
    FieldSizeOk Zero s ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    evalExtSize rho1 s :~: evalExtSize rho2 s
evalFieldSize0Eq FSZero _ _ = Refl
evalFieldSize0Eq FSInfty _ _ = Refl
evalFieldSize0Eq (FSVar lt) _ _ = case notLtZero lt of {}

-- | Closed 'PosSTy sig d Zero Zero' is completely independent of 'SizeEnv'.
posZeroEnvIndep ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (f :: STy) ->
    PosSTy sig d Zero Zero f ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    Red0 sig f rho1 e ->
    Red0 sig f rho2 e
posZeroEnvIndep _ _ _ _ _ _ (PSTVar lt) _ _ _ = case notLtZero lt of {}
posZeroEnvIndep _ _ _ _ _ STUnit PSTUnit _ _ r = redUnitCast r
posZeroEnvIndep _ _ _ _ _ STBool PSTBool _ _ r = redBoolCast r
posZeroEnvIndep _ _ _ _ _ STNat PSTNat _ _ r = redNatCast r
posZeroEnvIndep sig ws bound d leD (STProd a b) (PSTProd pa pb) rho1 rho2 (MkRedProd ea eb st ra rb) =
    MkRedProd ea eb st (posZeroEnvIndep sig ws bound d leD a pa rho1 rho2 ra) (posZeroEnvIndep sig ws bound d leD b pb rho1 rho2 rb)
posZeroEnvIndep sig ws bound d leD (STArr a b) (PSTArr pa pb) rho1 rho2 (MkRedArr norm fn) =
    MkRedArr norm (\x rx -> posZeroEnvIndep sig ws bound d leD b pb rho1 rho2 (fn x (posZeroEnvIndep sig ws bound d leD a pa rho2 rho1 rx)))
posZeroEnvIndep sig ws bound d leD (STList s a) (PSTList fs pa) rho1 rho2 (MkSListVal sl) =
    case evalFieldSize0Eq fs rho1 rho2 of
        Refl ->
            MkSListVal
                ( mapSListOrd
                    (evalExtSize rho1 s)
                    (natInfLERefl (evalExtSize rho1 s))
                    (\r -> posZeroEnvIndep sig ws bound d leD a pa rho1 rho2 r)
                    sl
                )
posZeroEnvIndep sig ws bound d leD (STMu d' s xs) (PSTMu lt ld fs eqLen pxs) rho1 rho2 (MkMuVal mv) =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' ->
            case evalFieldSize0Eq fs rho1 rho2 of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons ->
                            let pr = posZeroPayloadIndep sig ws bound d leD xs pxs rho1 rho2
                                rel = muDeclEnvMap sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs xs eqLen rho1 rho2 pr (lookupDeclCons sig d') wfCons
                             in MkMuVal (mapMuValOrd (evalExtSize rho1 s) rel (natInfLERefl (evalExtSize rho1 s)) mv)
posZeroEnvIndep sig ws bound d leD (STNu d' s xs) (PSTNu lt ld fs eqLen pxs) rho1 rho2 (MkNuVal nv) =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' ->
            case evalFieldSize0Eq fs rho1 rho2 of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons ->
                            let pr = posZeroPayloadIndep sig ws bound d leD xs pxs rho1 rho2
                                rel = nuDeclEnvMapEq sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs xs eqLen rho1 rho2 pr (lookupDeclCons sig d') wfCons
                             in MkNuVal (mapNuValOrdEq (evalExtSize rho1 s) rel nv)

-- | Build a 'PayloadRel' witnessing environment independence on closed 'PosSTys sig d Zero Zero'.
posZeroPayloadIndep ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (xs :: List STy) ->
    PosSTys sig d Zero Zero xs ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig xs xs rho1 rho2
posZeroPayloadIndep _ _ _ _ _ [] PSTsNil _ _ = PRNil
posZeroPayloadIndep sig ws bound d leD (x : xs) (PSTsCons px pxs) rho1 rho2 =
    PRCons
        ( \pre r -> case shiftNPosZero (lenEnv pre) px of
            Refl -> posZeroEnvIndep sig ws bound d leD x px (appendEnv pre rho1) (appendEnv pre rho2) r
        )
        (posZeroPayloadIndep sig ws bound d leD xs pxs rho1 rho2)

-- | Inspect a boolean with a type-level equality witness in both branches.
inspectBool :: foreach (b :: Bool) -> (b :~: False -> r) -> (b :~: True -> r) -> r
inspectBool False kF _ = kF Refl
inspectBool True _ kT = kT Refl

-- | Length preservation of 'shiftSTysSize'.
lenShiftSTysSizeRaw :: foreach (c :: Nat) (xs :: List STy) -> lenSTys (shiftSTysSize c xs) :~: lenSTys xs
lenShiftSTysSizeRaw _ [] = Refl
lenShiftSTysSizeRaw c (_ : xs) = case lenShiftSTysSizeRaw c xs of Refl -> Refl

-- | Length preservation of 'shiftSTysSizeN'.
lenShiftSTysSizeN :: foreach (k :: Nat) (xs :: List STy) -> lenSTys (shiftSTysSizeN k xs) :~: lenSTys xs
lenShiftSTysSizeN Zero _ = Refl
lenShiftSTysSizeN (Succ k) xs = case lenShiftSTysSizeRaw Zero (shiftSTysSizeN k xs) of
    Refl -> lenShiftSTysSizeN k xs

-- | @shiftSTysSizeN k (x : xs) :~: shiftSTySizeN k x : shiftSTysSizeN k xs@.
shiftSTysSizeNCons :: foreach (k :: Nat) (x :: STy) (xs :: List STy) -> shiftSTysSizeN k (x : xs) :~: shiftSTySizeN k x : shiftSTysSizeN k xs
shiftSTysSizeNCons Zero _ _ = Refl
shiftSTysSizeNCons (Succ k) x xs = case shiftSTysSizeNCons k x xs of Refl -> Refl

-- | Length preservation of 'instSTysParams' on 'PosSTys'.
lenInstSTysParamsZero ::
    foreach (k :: Nat) (as :: List STy) (s :: ExtSizeExpr) ->
    PosSTys sig d sd arity ts ->
    lenSTys (instSTysParams k as s ts) :~: lenSTys ts
lenInstSTysParamsZero _ _ _ PSTsNil = Refl
lenInstSTysParamsZero k as s (PSTsCons _ ts) = case lenInstSTysParamsZero k as s ts of Refl -> Refl

-- | Length preservation of 'substSTysSize'.
lenSubstSTysSizeRaw :: foreach (c :: Nat) (r :: SizeExpr) (xs :: List STy) -> lenSTys (substSTysSize c r xs) :~: lenSTys xs
lenSubstSTysSizeRaw _ _ [] = Refl
lenSubstSTysSizeRaw c r (_ : xs) = case lenSubstSTysSizeRaw c r xs of Refl -> Refl

-- | Split @orBool a b :~: False@ into @(a :~: False, b :~: False)@.
orBoolFalseL :: foreach (a :: Bool) (b :: Bool) -> orBool a b :~: False -> Tuple2 (a :~: False) (b :~: False)
orBoolFalseL False False Refl = (Refl, Refl)

-- | @Lookup sig d _@ implies @d < lenSSig sig@.
lookupLtLen :: Lookup sig d decl -> LTNat d (lenSSig sig)
lookupLtLen LHere = LESucc LEZero
lookupLtLen (LThere l) = LESucc (lookupLtLen l)

-- | 'instExtParam Zero (EFin Size0)' leaves a depth-0 field size unchanged.
instExtParamFieldZero :: FieldSizeOk Zero s -> instExtParam Zero (EFin Size0) s :~: s
instExtParamFieldZero FSZero = Refl
instExtParamFieldZero FSInfty = Refl
instExtParamFieldZero (FSVar lt) = case notLtZero lt of {}

-- | 'instExtParam (Succ Zero) (EFin Size0)' leaves a depth-1 field size unchanged.
instExtParamFieldOne :: FieldSizeOk (Succ Zero) s -> instExtParam (Succ Zero) (EFin Size0) s :~: s
instExtParamFieldOne FSZero = Refl
instExtParamFieldOne FSInfty = Refl
instExtParamFieldOne (FSVar (LESucc LEZero)) = Refl

-- | Covariant transport of 'PosSTy sig d Zero arity' across 'PayloadRel'.
posEnvMap0 ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (pre :: SizeEnv) (f :: STy) ->
    PosSTy sig d Zero arity f ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (instSTyParams Zero as1 (EFin Size0) f)) (appendEnv pre rho1) e ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (instSTyParams Zero as2 (EFin Size0) f)) (appendEnv pre rho2) e
posEnvMap0 _ _ _ _ _ _ _ eqLen _ _ pr pre (STVar _) (PSTVar lt) r = lookupPayloadRel lt eqLen pr pre r
posEnvMap0 _ _ _ _ _ _ _ _ _ _ _ pre STUnit PSTUnit r = case shiftNUnit (lenEnv pre) of Refl -> redUnitCast r
posEnvMap0 _ _ _ _ _ _ _ _ _ _ _ pre STBool PSTBool r = case shiftNBool (lenEnv pre) of Refl -> redBoolCast r
posEnvMap0 _ _ _ _ _ _ _ _ _ _ _ pre STNat PSTNat r = case shiftNNat (lenEnv pre) of Refl -> redNatCast r
posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre (STProd a b) (PSTProd pa pb) r =
    case shiftNProd (lenEnv pre) (instSTyParams Zero as1 (EFin Size0) a) (instSTyParams Zero as1 (EFin Size0) b) of
        Refl -> case shiftNProd (lenEnv pre) (instSTyParams Zero as2 (EFin Size0) a) (instSTyParams Zero as2 (EFin Size0) b) of
            Refl ->
                mapRedProd
                    (\rx -> posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre a pa rx)
                    (\rx -> posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre b pb rx)
                    r
posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre (STArr a b) (PSTArr pa pb) r =
    case posZeroNoArgs Zero as1 (EFin Size0) pa of
        Refl -> case posZeroNoArgs Zero as2 (EFin Size0) pa of
            Refl -> case shiftNArr (lenEnv pre) a (instSTyParams Zero as1 (EFin Size0) b) of
                Refl -> case shiftNArr (lenEnv pre) a (instSTyParams Zero as2 (EFin Size0) b) of
                    Refl -> case shiftNPosZero (lenEnv pre) pa of
                        Refl -> case r of
                            MkRedArr norm fn ->
                                MkRedArr
                                    norm
                                    ( \x rx ->
                                        posEnvMap0
                                            sig
                                            ws
                                            bound
                                            d
                                            leD
                                            as1
                                            as2
                                            eqLen
                                            rho1
                                            rho2
                                            pr
                                            pre
                                            b
                                            pb
                                            (fn x (posZeroEnvIndep sig ws bound d leD a pa (appendEnv pre rho2) (appendEnv pre rho1) rx))
                                    )
posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre (STList s a) (PSTList fs pa) r =
    case instExtParamFieldZero fs of
        Refl -> case shiftNList (lenEnv pre) s (instSTyParams Zero as1 (EFin Size0) a) of
            Refl -> case shiftNList (lenEnv pre) s (instSTyParams Zero as2 (EFin Size0) a) of
                Refl -> case shiftNExtZero (lenEnv pre) fs of
                    Refl -> case evalFieldSize0Eq fs (appendEnv pre rho1) (appendEnv pre rho2) of
                        Refl -> case r of
                            MkSListVal sl ->
                                MkSListVal
                                    ( mapSListOrd
                                        (evalExtSize (appendEnv pre rho1) s)
                                        (natInfLERefl (evalExtSize (appendEnv pre rho1) s))
                                        (\rx -> posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre a pa rx)
                                        sl
                                    )
posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre (STMu d' s xs) (PSTMu lt ld fs eqL pxs) r =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case instExtParamFieldZero fs of
            Refl -> case shiftNMu (lenEnv pre) d' s (instSTysParams Zero as1 (EFin Size0) xs) of
                Refl -> case shiftNMu (lenEnv pre) d' s (instSTysParams Zero as2 (EFin Size0) xs) of
                    Refl -> case shiftNExtZero (lenEnv pre) fs of
                        Refl -> case evalFieldSize0Eq fs (appendEnv pre rho1) (appendEnv pre rho2) of
                            Refl -> case lookupDeclConsEq ld of
                                Refl -> case lookupWfSDecl ws ld of
                                    WfSDecl wfCons -> case lenShiftSTysSizeN (lenEnv pre) (instSTysParams Zero as1 (EFin Size0) xs) of
                                        Refl -> case lenInstSTysParamsZero Zero as1 (EFin Size0) pxs of
                                            Refl -> case r of
                                                MkMuVal mv ->
                                                    MkMuVal
                                                        ( mapMuValOrd
                                                            (evalExtSize (appendEnv pre rho1) s)
                                                            ( muDeclEnvMap
                                                                sig
                                                                ws
                                                                bound'
                                                                d'
                                                                (ltSuccToLe (ltLeTrans lt leD))
                                                                (shiftSTysSizeN (lenEnv pre) (instSTysParams Zero as1 (EFin Size0) xs))
                                                                (shiftSTysSizeN (lenEnv pre) (instSTysParams Zero as2 (EFin Size0) xs))
                                                                eqL
                                                                (appendEnv pre rho1)
                                                                (appendEnv pre rho2)
                                                                (posEnvMap0List sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre xs pxs)
                                                                (lookupDeclCons sig d')
                                                                wfCons
                                                            )
                                                            (natInfLERefl (evalExtSize (appendEnv pre rho1) s))
                                                            mv
                                                        )
posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre (STNu d' s xs) (PSTNu lt ld fs eqL pxs) r =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case instExtParamFieldZero fs of
            Refl -> case shiftNNu (lenEnv pre) d' s (instSTysParams Zero as1 (EFin Size0) xs) of
                Refl -> case shiftNNu (lenEnv pre) d' s (instSTysParams Zero as2 (EFin Size0) xs) of
                    Refl -> case shiftNExtZero (lenEnv pre) fs of
                        Refl -> case evalFieldSize0Eq fs (appendEnv pre rho1) (appendEnv pre rho2) of
                            Refl -> case lookupDeclConsEq ld of
                                Refl -> case lookupWfSDecl ws ld of
                                    WfSDecl wfCons -> case lenShiftSTysSizeN (lenEnv pre) (instSTysParams Zero as1 (EFin Size0) xs) of
                                        Refl -> case lenInstSTysParamsZero Zero as1 (EFin Size0) pxs of
                                            Refl -> case r of
                                                MkNuVal nv ->
                                                    MkNuVal
                                                        ( mapNuValOrdEq
                                                            (evalExtSize (appendEnv pre rho1) s)
                                                            ( nuDeclEnvMapEq
                                                                sig
                                                                ws
                                                                bound'
                                                                d'
                                                                (ltSuccToLe (ltLeTrans lt leD))
                                                                (shiftSTysSizeN (lenEnv pre) (instSTysParams Zero as1 (EFin Size0) xs))
                                                                (shiftSTysSizeN (lenEnv pre) (instSTysParams Zero as2 (EFin Size0) xs))
                                                                eqL
                                                                (appendEnv pre rho1)
                                                                (appendEnv pre rho2)
                                                                (posEnvMap0List sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre xs pxs)
                                                                (lookupDeclCons sig d')
                                                                wfCons
                                                            )
                                                            nv
                                                        )

-- | Pointwise 'posEnvMap0' building a 'PayloadRel'.
posEnvMap0List ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (pre :: SizeEnv) (xs :: List STy) ->
    PosSTys sig d Zero arity xs ->
    PayloadRel
        sig
        (shiftSTysSizeN (lenEnv pre) (instSTysParams Zero as1 (EFin Size0) xs))
        (shiftSTysSizeN (lenEnv pre) (instSTysParams Zero as2 (EFin Size0) xs))
        (appendEnv pre rho1)
        (appendEnv pre rho2)
posEnvMap0List _ _ _ _ _ _ _ _ _ _ _ pre [] PSTsNil =
    case shiftSTysSizeNNil (lenEnv pre) of Refl -> PRNil
posEnvMap0List sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre (x : xs) (PSTsCons px pxs) =
    case shiftSTysSizeNCons (lenEnv pre) (instSTyParams Zero as1 (EFin Size0) x) (instSTysParams Zero as1 (EFin Size0) xs) of
        Refl -> case shiftSTysSizeNCons (lenEnv pre) (instSTyParams Zero as2 (EFin Size0) x) (instSTysParams Zero as2 (EFin Size0) xs) of
            Refl ->
                PRCons
                    ( \pre2 r ->
                        case appendEnvAssoc pre2 pre rho1 of
                            Refl -> case appendEnvAssoc pre2 pre rho2 of
                                Refl -> case lenAppendEnv pre2 pre of
                                    Refl -> case shiftSTySizeNPlus (lenEnv pre2) (lenEnv pre) (instSTyParams Zero as1 (EFin Size0) x) of
                                        Refl -> case shiftSTySizeNPlus (lenEnv pre2) (lenEnv pre) (instSTyParams Zero as2 (EFin Size0) x) of
                                            Refl -> posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr (appendEnv pre2 pre) x px r
                    )
                    (posEnvMap0List sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre xs pxs)

-- | Covariant transport of 'PosSTy sig d (Succ Zero) arity' across 'PayloadRel' under @m : rho@.
posEnvMap1 ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (pre :: SizeEnv) (m :: Nat) (f :: STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (SubstPayloadUnder1 as1 f)) (appendEnv pre (m : rho1)) e ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (SubstPayloadUnder1 as2 f)) (appendEnv pre (m : rho2)) e
posEnvMap1 _ _ _ _ _ as1 as2 eqLen rho1 rho2 pr pre m (STVar _) (PSTVar lt) r =
    lookupPayloadRel1 as1 as2 rho1 rho2 lt eqLen pr pre m r
posEnvMap1 _ _ _ _ _ _ _ _ _ _ _ pre _ STUnit PSTUnit r = case shiftNUnit (lenEnv pre) of Refl -> redUnitCast r
posEnvMap1 _ _ _ _ _ _ _ _ _ _ _ pre _ STBool PSTBool r = case shiftNBool (lenEnv pre) of Refl -> redBoolCast r
posEnvMap1 _ _ _ _ _ _ _ _ _ _ _ pre _ STNat PSTNat r = case shiftNNat (lenEnv pre) of Refl -> redNatCast r
posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m (STProd a b) (PSTProd pa pb) r =
    case shiftNProd (lenEnv pre) (instSTyParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) a) (instSTyParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) b) of
        Refl -> case shiftNProd (lenEnv pre) (instSTyParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) a) (instSTyParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) b) of
            Refl ->
                mapRedProd
                    (\rx -> posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m a pa rx)
                    (\rx -> posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m b pb rx)
                    r
posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m (STArr a b) (PSTArr pa pb) r =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) pa of
            Refl -> case shiftNArr (lenEnv pre) a (instSTyParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) b) of
                Refl -> case shiftNArr (lenEnv pre) a (instSTyParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) b) of
                    Refl -> case shiftNPosZero (lenEnv pre) pa of
                        Refl -> case r of
                            MkRedArr norm fn ->
                                MkRedArr
                                    norm
                                    ( \x rx ->
                                        posEnvMap1
                                            sig
                                            ws
                                            bound
                                            d
                                            leD
                                            as1
                                            as2
                                            eqLen
                                            rho1
                                            rho2
                                            pr
                                            pre
                                            m
                                            b
                                            pb
                                            (fn x (posZeroEnvIndep sig ws bound d leD a pa (appendEnv pre (m : rho2)) (appendEnv pre (m : rho1)) rx))
                                    )
posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m (STList s a) (PSTList fs pa) r =
    case instExtParamFieldOne fs of
        Refl -> case shiftNList (lenEnv pre) s (instSTyParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) a) of
            Refl -> case shiftNList (lenEnv pre) s (instSTyParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) a) of
                Refl -> case evalShiftNFieldSize1 pre m rho1 s fs of
                    Refl -> case evalShiftNFieldSize1 pre m rho2 s fs of
                        Refl -> case r of
                            MkSListVal sl ->
                                MkSListVal
                                    ( mapSListOrd
                                        (evalFieldSize1 m s)
                                        (natInfLERefl (evalFieldSize1 m s))
                                        (\rx -> posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m a pa rx)
                                        sl
                                    )
posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m (STMu d' s xs) (PSTMu lt ld fs eqL pxs) r =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case instExtParamFieldOne fs of
            Refl -> case shiftNMu (lenEnv pre) d' s (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs) of
                Refl -> case shiftNMu (lenEnv pre) d' s (instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs) of
                    Refl -> case evalShiftNFieldSize1 pre m rho1 s fs of
                        Refl -> case evalShiftNFieldSize1 pre m rho2 s fs of
                            Refl -> case lookupDeclConsEq ld of
                                Refl -> case lookupWfSDecl ws ld of
                                    WfSDecl wfCons -> case lenShiftSTysSizeN (lenEnv pre) (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs) of
                                        Refl -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) pxs of
                                            Refl -> case r of
                                                MkMuVal mv ->
                                                    MkMuVal
                                                        ( mapMuValOrd
                                                            (evalFieldSize1 m s)
                                                            ( muDeclEnvMap
                                                                sig
                                                                ws
                                                                bound'
                                                                d'
                                                                (ltSuccToLe (ltLeTrans lt leD))
                                                                (shiftSTysSizeN (lenEnv pre) (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs))
                                                                (shiftSTysSizeN (lenEnv pre) (instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs))
                                                                eqL
                                                                (appendEnv pre (m : rho1))
                                                                (appendEnv pre (m : rho2))
                                                                (posEnvMap1List sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m xs pxs)
                                                                (lookupDeclCons sig d')
                                                                wfCons
                                                            )
                                                            (natInfLERefl (evalFieldSize1 m s))
                                                            mv
                                                        )
posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m (STNu d' s xs) (PSTNu lt ld fs eqL pxs) r =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case instExtParamFieldOne fs of
            Refl -> case shiftNNu (lenEnv pre) d' s (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs) of
                Refl -> case shiftNNu (lenEnv pre) d' s (instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs) of
                    Refl -> case evalShiftNFieldSize1 pre m rho1 s fs of
                        Refl -> case evalShiftNFieldSize1 pre m rho2 s fs of
                            Refl -> case lookupDeclConsEq ld of
                                Refl -> case lookupWfSDecl ws ld of
                                    WfSDecl wfCons -> case lenShiftSTysSizeN (lenEnv pre) (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs) of
                                        Refl -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) pxs of
                                            Refl -> case r of
                                                MkNuVal nv ->
                                                    MkNuVal
                                                        ( mapNuValOrdEq
                                                            (evalFieldSize1 m s)
                                                            ( nuDeclEnvMapEq
                                                                sig
                                                                ws
                                                                bound'
                                                                d'
                                                                (ltSuccToLe (ltLeTrans lt leD))
                                                                (shiftSTysSizeN (lenEnv pre) (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs))
                                                                (shiftSTysSizeN (lenEnv pre) (instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs))
                                                                eqL
                                                                (appendEnv pre (m : rho1))
                                                                (appendEnv pre (m : rho2))
                                                                (posEnvMap1List sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m xs pxs)
                                                                (lookupDeclCons sig d')
                                                                wfCons
                                                            )
                                                            nv
                                                        )

-- | Pointwise 'posEnvMap1' building a 'PayloadRel'.
posEnvMap1List ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (pre :: SizeEnv) (m :: Nat) (xs :: List STy) ->
    PosSTys sig d (Succ Zero) arity xs ->
    PayloadRel
        sig
        (shiftSTysSizeN (lenEnv pre) (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs))
        (shiftSTysSizeN (lenEnv pre) (instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs))
        (appendEnv pre (m : rho1))
        (appendEnv pre (m : rho2))
posEnvMap1List _ _ _ _ _ _ _ _ _ _ _ pre _ [] PSTsNil =
    case shiftSTysSizeNNil (lenEnv pre) of Refl -> PRNil
posEnvMap1List sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m (x : xs) (PSTsCons px pxs) =
    case shiftSTysSizeNCons (lenEnv pre) (instSTyParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) x) (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs) of
        Refl -> case shiftSTysSizeNCons (lenEnv pre) (instSTyParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) x) (instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs) of
            Refl ->
                PRCons
                    ( \pre2 r ->
                        case appendEnvAssoc pre2 pre (m : rho1) of
                            Refl -> case appendEnvAssoc pre2 pre (m : rho2) of
                                Refl -> case lenAppendEnv pre2 pre of
                                    Refl -> case shiftSTySizeNPlus (lenEnv pre2) (lenEnv pre) (instSTyParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) x) of
                                        Refl -> case shiftSTySizeNPlus (lenEnv pre2) (lenEnv pre) (instSTyParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) x) of
                                            Refl -> posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr (appendEnv pre2 pre) m x px r
                    )
                    (posEnvMap1List sig ws bound d leD as1 as2 eqLen rho1 rho2 pr pre m xs pxs)

-- | Transport a non-recursive 'MuFieldOk sig d arity True f' (when @mentionsDecl d f ~ False@).
muFieldNonRecMap ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (m :: Nat) (f :: STy) ->
    MuFieldOk sig d arity True f ->
    mentionsDecl d f :~: False ->
    Red0 sig (SubstPayloadUnder1 as1 f) (m : rho1) e ->
    Red0 sig (SubstPayloadUnder1 as2 f) (m : rho2) e
muFieldNonRecMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr m f (MFBaseEx _ pf) _ r =
    posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr [] m f pf r
muFieldNonRecMap _ _ _ d _ _ _ _ _ _ _ _ _ MFSelf eqFalse _ =
    case eqNatRefl d of Refl -> case eqFalse of {}
muFieldNonRecMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr m (STList s inner) (MFListSelf fs pin) eqFalse r =
    case instExtParamFieldOne fs of
        Refl -> case evalShiftNFieldSize1 [] m rho1 s fs of
            Refl -> case evalShiftNFieldSize1 [] m rho2 s fs of
                Refl -> case r of
                    MkSListVal sl ->
                        MkSListVal
                            ( mapSListOrd
                                (evalFieldSize1 m s)
                                (natInfLERefl (evalFieldSize1 m s))
                                (\rx -> muFieldNonRecMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr m inner pin eqFalse rx)
                                sl
                            )
muFieldNonRecMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr m (STProd a b) (MFProd pa pb) eqFalse r =
    case orBoolFalseL (mentionsDecl d a) (mentionsDecl d b) eqFalse of
        (eqA, eqB) ->
            mapRedProd
                (\rx -> muFieldNonRecMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr m a pa eqA rx)
                (\rx -> muFieldNonRecMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr m b pb eqB rx)
                r
muFieldNonRecMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr m (STArr a b) (MFArr pa pb) eqFalse (MkRedArr norm fn) =
    case posNoSelf pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) pa of
            Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) pa of
                Refl ->
                    MkRedArr
                        norm
                        ( \x rx ->
                            muFieldNonRecMap
                                sig
                                ws
                                bound
                                d
                                leD
                                as1
                                as2
                                eqLen
                                rho1
                                rho2
                                pr
                                m
                                b
                                pb
                                eqFalse
                                (fn x (posZeroEnvIndep sig ws bound d leD a pa (m : rho2) (m : rho1) rx))
                        )

-- | Build 'MuBinRel' for all constructors of an inductive declaration @d@ at root 'BPHere'.
muDeclEnvMap ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig InductiveDecl d arity cons ->
    MuBinRel (Red0Bin sig (muConsTree d as1 cons)) (Red0Bin sig (muConsTree d as2 cons)) (MKDecl (muConsCodes d cons)) BPHere rho1 rho2
muDeclEnvMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr cons wfCons =
    muDeclEnvMapAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr cons wfCons Refl Refl

-- | Path-parameterized builder for 'muDeclEnvMap'.
muDeclEnvMapAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig InductiveDecl d arity cons ->
    BinSub root1 p :~: Red0Bin sig (muConsTree d as1 cons) ->
    BinSub root2 p :~: Red0Bin sig (muConsTree d as2 cons) ->
    MuBinRel root1 root2 (MKDecl (muConsCodes d cons)) p rho1 rho2
muDeclEnvMapAt _ _ _ _ _ _ _ _ _ _ _ [] WfSConsNil _ _ = MBRDeclNil
muDeclEnvMapAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr (MkSCon hasEx fs : cons) (WfSConsCons (WfSMuCon mfs) rest) Refl Refl =
    MBRDeclCons
        (muFieldsEnvMapAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr hasEx fs mfs Refl Refl)
        (muDeclEnvMapAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr cons rest Refl Refl)

-- | Build 'MuBinRel' for one inductive constructor's fields at path @p@.
muFieldsEnvMapAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (hasEx :: Bool) (fs :: List STy) ->
    MuFieldsOk sig d arity hasEx fs ->
    BinSub root1 p :~: Red0Bin sig (muFieldsTree d hasEx as1 fs) ->
    BinSub root2 p :~: Red0Bin sig (muFieldsTree d hasEx as2 fs) ->
    MuBinRel root1 root2 (MKFields (muFieldsCodes d hasEx fs)) p rho1 rho2
muFieldsEnvMapAt _ _ _ _ _ _ _ _ _ _ _ _ [] MFsNil _ _ = MBRFieldsNil
muFieldsEnvMapAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr hasEx (f : fs) (MFsCons mf mfs) Refl Refl =
    MBRFieldsCons
        (muFieldEnvMapAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr hasEx f mf Refl Refl)
        (muFieldsEnvMapAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr hasEx fs mfs Refl Refl)

-- | Build 'MuBinRel' for one inductive field at path @p@.
muFieldEnvMapAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (hasEx :: Bool) (f :: STy) ->
    MuFieldOk sig d arity hasEx f ->
    BinSub root1 p :~: Red0Bin sig (muFieldTree d hasEx as1 f) ->
    BinSub root2 p :~: Red0Bin sig (muFieldTree d hasEx as2 f) ->
    MuBinRel root1 root2 (MKField (muFieldCode d hasEx f)) p rho1 rho2

-- | Recursive branch of 'muFieldEnvMapAt' when @mentionsDecl d f :~: True@.
muFieldEnvMapTrueAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (f :: STy) ->
    MuFieldOk sig d arity True f ->
    mentionsDecl d f :~: True ->
    BinSub root1 p :~: Red0Bin sig (muFieldTreeIf True d as1 f) ->
    BinSub root2 p :~: Red0Bin sig (muFieldTreeIf True d as2 f) ->
    MuBinRel root1 root2 (MKField (muFieldCodeIf True d f)) p rho1 rho2
muFieldEnvMapTrueAt _ _ _ _ _ _ _ _ _ _ _ _ (MFBaseEx _ pf) eqTrue _ _ =
    case posNoSelf pf of Refl -> case eqTrue of {}
muFieldEnvMapTrueAt _ _ _ _ _ _ _ _ _ _ _ _ MFSelf _ _ _ = MBRSelf
muFieldEnvMapTrueAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr (STList _ inner) (MFListSelf _ pin) _ Refl Refl =
    MBRList (muFieldEnvMapAt @root1 @root2 @p sig ws bound d leD as1 as2 eqLen rho1 rho2 pr True inner pin Refl Refl)
muFieldEnvMapTrueAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr (STProd x y) (MFProd pa pb) _ Refl Refl =
    MBRProd
        (muFieldEnvMapAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr True x pa Refl Refl)
        (muFieldEnvMapAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr True y pb Refl Refl)
muFieldEnvMapTrueAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr (STArr x y) (MFArr pa pb) _ Refl Refl =
    MBRArr
        (\r -> posZeroEnvIndep sig ws bound d leD x pa rho2 rho1 r)
        (muFieldEnvMapAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr True y pb Refl Refl)

muFieldEnvMapAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr False f (MFBase pf) Refl Refl =
    MBRBaseNoEx (\r -> posEnvMap0 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr [] f pf r)
muFieldEnvMapAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr True f mf eq1 eq2 =
    inspectBool
        (mentionsDecl d f)
        ( \eqFalse -> case eqFalse of
            Refl -> case eq1 of
                Refl -> case eq2 of
                    Refl -> MBRBaseEx (\m r -> muFieldNonRecMap sig ws bound d leD as1 as2 eqLen rho1 rho2 pr m f mf eqFalse r)
        )
        ( \eqTrue -> case eqTrue of
            Refl -> muFieldEnvMapTrueAt @root1 @root2 @p sig ws bound d leD as1 as2 eqLen rho1 rho2 pr f mf eqTrue eq1 eq2
        )

-- | A 'PosSTy' never produces 'STDelayed', so 'nuFieldTree' reduces to 'BLeaf'.
posNoDelayed :: forall a0 sig d0 sd ar t. PosSTy sig d0 sd ar t -> nuFieldTree a0 t :~: BLeaf (SubstPayloadUnder1 a0 t)
posNoDelayed (PSTVar _) = Refl
posNoDelayed PSTUnit = Refl
posNoDelayed PSTBool = Refl
posNoDelayed PSTNat = Refl
posNoDelayed (PSTProd _ _) = Refl
posNoDelayed (PSTArr _ _) = Refl
posNoDelayed (PSTList _ _) = Refl
posNoDelayed (PSTMu _ _ _ _ _) = Refl
posNoDelayed (PSTNu _ _ _ _ _) = Refl

-- | A 'PosSTy' never produces 'STDelayed', so 'nuFieldCode' reduces to 'NCBase'.
posNoDelayedCode :: PosSTy sig d0 sd ar t -> nuFieldCode t :~: NCBase
posNoDelayedCode (PSTVar _) = Refl
posNoDelayedCode PSTUnit = Refl
posNoDelayedCode PSTBool = Refl
posNoDelayedCode PSTNat = Refl
posNoDelayedCode (PSTProd _ _) = Refl
posNoDelayedCode (PSTArr _ _) = Refl
posNoDelayedCode (PSTList _ _) = Refl
posNoDelayedCode (PSTMu _ _ _ _ _) = Refl
posNoDelayedCode (PSTNu _ _ _ _ _) = Refl

-- | Build equal-size 'NuBinRelEq' for all constructors of a coinductive declaration @d@ at root 'BPHere'.
nuDeclEnvMapEq ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    NuBinRelEq (Red0Bin sig (nuConsTree as1 cons)) (Red0Bin sig (nuConsTree as2 cons)) (NKDecl (nuConsCodes cons)) BPHere rho1 rho2
nuDeclEnvMapEq sig ws bound d leD as1 as2 eqLen rho1 rho2 pr cons wfCons =
    nuDeclEnvMapEqAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr cons wfCons Refl Refl

-- | Path-parameterized builder for 'nuDeclEnvMapEq'.
nuDeclEnvMapEqAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    BinSub root1 p :~: Red0Bin sig (nuConsTree as1 cons) ->
    BinSub root2 p :~: Red0Bin sig (nuConsTree as2 cons) ->
    NuBinRelEq root1 root2 (NKDecl (nuConsCodes cons)) p rho1 rho2
nuDeclEnvMapEqAt _ _ _ _ _ _ _ _ _ _ _ [] WfSConsNil _ _ = NBREqDeclNil
nuDeclEnvMapEqAt _ _ _ _ _ _ _ _ _ _ _ (MkSCon True _ : _) (WfSConsCons wfc _) _ _ = case wfc of {}
nuDeclEnvMapEqAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr (MkSCon False fs : cons) (WfSConsCons (WfSNuCon nfs) rest) Refl Refl =
    NBREqDeclCons
        (nuFieldsEnvMapEqAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr fs nfs Refl Refl)
        (nuDeclEnvMapEqAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr cons rest Refl Refl)

-- | Build equal-size 'NuBinRelEq' for one coinductive constructor's fields at path @p@.
nuFieldsEnvMapEqAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (fs :: List STy) ->
    NuFieldsOk sig d arity fs ->
    BinSub root1 p :~: Red0Bin sig (nuFieldsTree as1 fs) ->
    BinSub root2 p :~: Red0Bin sig (nuFieldsTree as2 fs) ->
    NuBinRelEq root1 root2 (NKFields (nuFieldsCodes fs)) p rho1 rho2
nuFieldsEnvMapEqAt _ _ _ _ _ _ _ _ _ _ _ [] NFsNil _ _ = NBREqFieldsNil
nuFieldsEnvMapEqAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr (f : fs) (NFsCons nf nfs) Refl Refl =
    NBREqFieldsCons
        (nuFieldEnvMapEqAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr f nf Refl Refl)
        (nuFieldsEnvMapEqAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen rho1 rho2 pr fs nfs Refl Refl)

-- | Build equal-size 'NuBinRelEq' for one coinductive field at path @p@.
nuFieldEnvMapEqAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (f :: STy) ->
    NuFieldOk sig d arity f ->
    BinSub root1 p :~: Red0Bin sig (nuFieldTree as1 f) ->
    BinSub root2 p :~: Red0Bin sig (nuFieldTree as2 f) ->
    NuBinRelEq root1 root2 (NKField (nuFieldCode f)) p rho1 rho2
nuFieldEnvMapEqAt sig ws bound d leD as1 as2 eqLen rho1 rho2 pr f (NFBase _ pf) eq1 eq2 =
    case posNoDelayed @as1 pf of
        Refl -> case posNoDelayed @as2 pf of
            Refl -> case posNoDelayedCode pf of
                Refl -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> NBREqBase (\n r -> posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr [] n f pf r)
nuFieldEnvMapEqAt _ _ _ _ _ _ _ _ _ _ _ _ NFDelaySelf _ _ = NBREqDelaySelf
nuFieldEnvMapEqAt sig ws bound d leD _ _ _ rho1 rho2 _ (STDelayed _ (STArr a _)) (NFDelayArr pa) Refl Refl =
    NBREqDelayArr (\r -> posZeroEnvIndep sig ws bound d leD a pa rho2 rho1 r)

--------------------------------------------------------------------------------
-- Syntactic shift/subst commutation and WfSTy preservation helpers
--------------------------------------------------------------------------------

-- | Size substitution commutes with type-variable shifting.
substSizeShiftTypeSTy ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (t :: STy) ->
    substSTySize c r (shiftSTyType k t) :~: shiftSTyType k (substSTySize c r t)
substSizeShiftTypeSTy _ _ _ (STVar _) = Refl
substSizeShiftTypeSTy _ _ _ STUnit = Refl
substSizeShiftTypeSTy _ _ _ STBool = Refl
substSizeShiftTypeSTy _ _ _ STNat = Refl
substSizeShiftTypeSTy c r k (STProd a b) = case substSizeShiftTypeSTy c r k a of
    Refl -> case substSizeShiftTypeSTy c r k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STArr a b) = case substSizeShiftTypeSTy c r k a of
    Refl -> case substSizeShiftTypeSTy c r k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STAllSize b) = case substSizeShiftTypeSTy (Succ c) (shiftSize Zero r) k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STLtArr _ _ b) = case substSizeShiftTypeSTy c r k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STLeArr _ _ b) = case substSizeShiftTypeSTy c r k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STDelayed _ b) = case substSizeShiftTypeSTy (Succ c) (shiftSize Zero r) k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STList _ a) = case substSizeShiftTypeSTy c r k a of Refl -> Refl
substSizeShiftTypeSTy c r k (STMu _ _ as) = case substSizeShiftTypeSTys c r k as of Refl -> Refl
substSizeShiftTypeSTy c r k (STNu _ _ as) = case substSizeShiftTypeSTys c r k as of Refl -> Refl
substSizeShiftTypeSTy c r k (STAllType b) = case substSizeShiftTypeSTy c r (Succ k) b of Refl -> Refl

-- | Pointwise 'substSizeShiftTypeSTy'.
substSizeShiftTypeSTys ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (ts :: List STy) ->
    substSTysSize c r (shiftSTysType k ts) :~: shiftSTysType k (substSTysSize c r ts)
substSizeShiftTypeSTys _ _ _ [] = Refl
substSizeShiftTypeSTys c r k (t : ts) = case substSizeShiftTypeSTy c r k t of
    Refl -> case substSizeShiftTypeSTys c r k ts of Refl -> Refl

-- | Size substitution commutes with type substitution.
substSizeSubstTypeSTy ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (u :: STy) (t :: STy) ->
    substSTySize c r (substSTyType k u t) :~: substSTyType k (substSTySize c r u) (substSTySize c r t)
substSizeSubstTypeSTy c r k u (STVar x) = case thick k x of
    Nothing -> Refl
    Just _ -> Refl
substSizeSubstTypeSTy _ _ _ _ STUnit = Refl
substSizeSubstTypeSTy _ _ _ _ STBool = Refl
substSizeSubstTypeSTy _ _ _ _ STNat = Refl
substSizeSubstTypeSTy c r k u (STProd a b) = case substSizeSubstTypeSTy c r k u a of
    Refl -> case substSizeSubstTypeSTy c r k u b of Refl -> Refl
substSizeSubstTypeSTy c r k u (STArr a b) = case substSizeSubstTypeSTy c r k u a of
    Refl -> case substSizeSubstTypeSTy c r k u b of Refl -> Refl
substSizeSubstTypeSTy c r k u (STAllSize b) =
    case substSizeSubstTypeSTy (Succ c) (shiftSize Zero r) k (shiftSTySize Zero u) b of
        Refl -> case shiftSubstSTySize Zero c LEZero r u of Refl -> Refl
substSizeSubstTypeSTy c r k u (STLtArr _ _ b) = case substSizeSubstTypeSTy c r k u b of Refl -> Refl
substSizeSubstTypeSTy c r k u (STLeArr _ _ b) = case substSizeSubstTypeSTy c r k u b of Refl -> Refl
substSizeSubstTypeSTy c r k u (STDelayed _ b) =
    case substSizeSubstTypeSTy (Succ c) (shiftSize Zero r) k (shiftSTySize Zero u) b of
        Refl -> case shiftSubstSTySize Zero c LEZero r u of Refl -> Refl
substSizeSubstTypeSTy c r k u (STList _ a) = case substSizeSubstTypeSTy c r k u a of Refl -> Refl
substSizeSubstTypeSTy c r k u (STMu _ _ as) = case substSizeSubstTypeSTys c r k u as of Refl -> Refl
substSizeSubstTypeSTy c r k u (STNu _ _ as) = case substSizeSubstTypeSTys c r k u as of Refl -> Refl
substSizeSubstTypeSTy c r k u (STAllType b) =
    case substSizeSubstTypeSTy c r (Succ k) (shiftSTyType Zero u) b of
        Refl -> case substSizeShiftTypeSTy c r Zero u of Refl -> Refl

-- | Pointwise 'substSizeSubstTypeSTy'.
substSizeSubstTypeSTys ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (u :: STy) (ts :: List STy) ->
    substSTysSize c r (substSTysType k u ts) :~: substSTysType k (substSTySize c r u) (substSTysSize c r ts)
substSizeSubstTypeSTys _ _ _ _ [] = Refl
substSizeSubstTypeSTys c r k u (t : ts) = case substSizeSubstTypeSTy c r k u t of
    Refl -> case substSizeSubstTypeSTys c r k u ts of Refl -> Refl

-- | Size shifting preserves 'WfSTy'.
wfShiftSTySize :: foreach (c :: Nat) -> WfSTy sig tvCount lvl t -> WfSTy sig tvCount lvl (shiftSTySize c t)
wfShiftSTySize _ (WfSTVar lt) = WfSTVar lt
wfShiftSTySize _ WfSTUnit = WfSTUnit
wfShiftSTySize _ WfSTBool = WfSTBool
wfShiftSTySize _ WfSTNat = WfSTNat
wfShiftSTySize c (WfSTProd a b) = WfSTProd (wfShiftSTySize c a) (wfShiftSTySize c b)
wfShiftSTySize c (WfSTArr a b) = WfSTArr (wfShiftSTySize c a) (wfShiftSTySize c b)
wfShiftSTySize c (WfSTAllSize b) = WfSTAllSize (wfShiftSTySize (Succ c) b)
wfShiftSTySize c (WfSTLtArr b) = WfSTLtArr (wfShiftSTySize c b)
wfShiftSTySize c (WfSTLeArr b) = WfSTLeArr (wfShiftSTySize c b)
wfShiftSTySize c (WfSTDelayed b) = WfSTDelayed (wfShiftSTySize (Succ c) b)
wfShiftSTySize c (WfSTList a) = WfSTList (wfShiftSTySize c a)
wfShiftSTySize c (WfSTMu ld eqLen as) =
    WfSTMu ld (case lenShiftSTysSizeWf c as of Refl -> eqLen) (wfShiftSTysSize c as)
wfShiftSTySize c (WfSTNu ld eqLen as) =
    WfSTNu ld (case lenShiftSTysSizeWf c as of Refl -> eqLen) (wfShiftSTysSize c as)
wfShiftSTySize c (WfSTAllType b) = WfSTAllType (wfShiftSTySize c b)
wfShiftSTySize c (WfST0To1 a) = WfST0To1 (wfShiftSTySize c a)

-- | Length preservation of 'shiftSTysSize' indexed by 'WfSTys'.
lenShiftSTysSizeWf :: foreach (c :: Nat) -> WfSTys sig tvCount ts -> lenSTys (shiftSTysSize c ts) :~: lenSTys ts
lenShiftSTysSizeWf _ WfSTysNil = Refl
lenShiftSTysSizeWf c (WfSTysCons _ rest) = case lenShiftSTysSizeWf c rest of Refl -> Refl

-- | Pointwise 'wfShiftSTySize'.
wfShiftSTysSize :: foreach (c :: Nat) -> WfSTys sig tvCount ts -> WfSTys sig tvCount (shiftSTysSize c ts)
wfShiftSTysSize _ WfSTysNil = WfSTysNil
wfShiftSTysSize c (WfSTysCons t ts) = WfSTysCons (wfShiftSTySize c t) (wfShiftSTysSize c ts)

-- | Repeated zero-cutoff size shifting preserves 'WfSTy'.
wfShiftSTySizeN :: foreach (k :: Nat) -> WfSTy sig tvCount lvl t -> WfSTy sig tvCount lvl (shiftSTySizeN k t)
wfShiftSTySizeN Zero w = w
wfShiftSTySizeN (Succ k) w = wfShiftSTySize Zero (wfShiftSTySizeN k w)

-- | Length preservation of 'substSTysSize' indexed by 'WfSTys'.
lenSubstSTysSizeWf :: foreach (c :: Nat) (r :: SizeExpr) -> WfSTys sig tvCount ts -> lenSTys (substSTysSize c r ts) :~: lenSTys ts
lenSubstSTysSizeWf _ _ WfSTysNil = Refl
lenSubstSTysSizeWf c r (WfSTysCons _ rest) = case lenSubstSTysSizeWf c r rest of Refl -> Refl

-- | Size substitution preserves 'WfSTy'.
wfSubstSTySize :: foreach (c :: Nat) (r :: SizeExpr) -> WfSTy sig tvCount lvl t -> WfSTy sig tvCount lvl (substSTySize c r t)
wfSubstSTySize _ _ (WfSTVar lt) = WfSTVar lt
wfSubstSTySize _ _ WfSTUnit = WfSTUnit
wfSubstSTySize _ _ WfSTBool = WfSTBool
wfSubstSTySize _ _ WfSTNat = WfSTNat
wfSubstSTySize c r (WfSTProd a b) = WfSTProd (wfSubstSTySize c r a) (wfSubstSTySize c r b)
wfSubstSTySize c r (WfSTArr a b) = WfSTArr (wfSubstSTySize c r a) (wfSubstSTySize c r b)
wfSubstSTySize c r (WfSTAllSize b) = WfSTAllSize (wfSubstSTySize (Succ c) (shiftSize Zero r) b)
wfSubstSTySize c r (WfSTLtArr b) = WfSTLtArr (wfSubstSTySize c r b)
wfSubstSTySize c r (WfSTLeArr b) = WfSTLeArr (wfSubstSTySize c r b)
wfSubstSTySize c r (WfSTDelayed b) = WfSTDelayed (wfSubstSTySize (Succ c) (shiftSize Zero r) b)
wfSubstSTySize c r (WfSTList a) = WfSTList (wfSubstSTySize c r a)
wfSubstSTySize c r (WfSTMu ld eqLen as) =
    WfSTMu ld (case lenSubstSTysSizeWf c r as of Refl -> eqLen) (wfSubstSTysSize c r as)
wfSubstSTySize c r (WfSTNu ld eqLen as) =
    WfSTNu ld (case lenSubstSTysSizeWf c r as of Refl -> eqLen) (wfSubstSTysSize c r as)
wfSubstSTySize c r (WfSTAllType b) = WfSTAllType (wfSubstSTySize c r b)
wfSubstSTySize c r (WfST0To1 a) = WfST0To1 (wfSubstSTySize c r a)

-- | Pointwise 'wfSubstSTySize'.
wfSubstSTysSize :: foreach (c :: Nat) (r :: SizeExpr) -> WfSTys sig tvCount ts -> WfSTys sig tvCount (substSTysSize c r ts)
wfSubstSTysSize _ _ WfSTysNil = WfSTysNil
wfSubstSTysSize c r (WfSTysCons t ts) = WfSTysCons (wfSubstSTySize c r t) (wfSubstSTysSize c r ts)

-- | Shifting a bounded variable preserves @LTNat x n -> LTNat (shiftVar c x) (Succ n)@.
shiftVarLtSucc :: foreach (c :: Nat) (x :: Nat) (n :: Nat) -> LTNat x n -> LTNat (shiftVar c x) (Succ n)
shiftVarLtSucc c x _ lt = case dich c x of
    DichGt ltXC -> case shiftVarLt c x ltXC of Refl -> leSuccR lt
    DichLe leCX -> case shiftVarGe c x leCX of Refl -> LESucc lt

-- | Length preservation of 'shiftSTysType' indexed by 'WfSTys'.
lenShiftSTysTypeWf :: foreach (c :: Nat) -> WfSTys sig tvCount ts -> lenSTys (shiftSTysType c ts) :~: lenSTys ts
lenShiftSTysTypeWf _ WfSTysNil = Refl
lenShiftSTysTypeWf c (WfSTysCons _ rest) = case lenShiftSTysTypeWf c rest of Refl -> Refl

-- | Type-variable shifting preserves 'WfSTy' while incrementing @tvCount@.
wfShiftSTyType ::
    foreach (c :: Nat) (tvCount :: Nat) (t :: STy) ->
    WfSTy sig tvCount lvl t ->
    WfSTy sig (Succ tvCount) lvl (shiftSTyType c t)
wfShiftSTyType c tvCount (STVar x) (WfSTVar lt) = WfSTVar (shiftVarLtSucc c x tvCount lt)
wfShiftSTyType _ _ STUnit WfSTUnit = WfSTUnit
wfShiftSTyType _ _ STBool WfSTBool = WfSTBool
wfShiftSTyType _ _ STNat WfSTNat = WfSTNat
wfShiftSTyType c tvCount (STProd a b) (WfSTProd wa wb) =
    WfSTProd (wfShiftSTyType c tvCount a wa) (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STArr a b) (WfSTArr wa wb) =
    WfSTArr (wfShiftSTyType c tvCount a wa) (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STAllSize b) (WfSTAllSize wb) =
    WfSTAllSize (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STLtArr _ _ b) (WfSTLtArr wb) =
    WfSTLtArr (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STLeArr _ _ b) (WfSTLeArr wb) =
    WfSTLeArr (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STDelayed _ b) (WfSTDelayed wb) =
    WfSTDelayed (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STList _ a) (WfSTList wa) =
    WfSTList (wfShiftSTyType c tvCount a wa)
wfShiftSTyType c tvCount (STMu _ _ as) (WfSTMu ld eqLen was) =
    WfSTMu ld (case lenShiftSTysTypeWf c was of Refl -> eqLen) (wfShiftSTysType c tvCount as was)
wfShiftSTyType c tvCount (STNu _ _ as) (WfSTNu ld eqLen was) =
    WfSTNu ld (case lenShiftSTysTypeWf c was of Refl -> eqLen) (wfShiftSTysType c tvCount as was)
wfShiftSTyType c tvCount (STAllType b) (WfSTAllType wb) =
    WfSTAllType (wfShiftSTyType (Succ c) (Succ tvCount) b wb)
wfShiftSTyType c tvCount t (WfST0To1 w) = WfST0To1 (wfShiftSTyType c tvCount t w)

-- | Pointwise 'wfShiftSTyType'.
wfShiftSTysType ::
    foreach (c :: Nat) (tvCount :: Nat) (ts :: List STy) ->
    WfSTys sig tvCount ts ->
    WfSTys sig (Succ tvCount) (shiftSTysType c ts)
wfShiftSTysType _ _ [] WfSTysNil = WfSTysNil
wfShiftSTysType c tvCount (t : ts) (WfSTysCons wt wts) =
    WfSTysCons (wfShiftSTyType c tvCount t wt) (wfShiftSTysType c tvCount ts wts)

-- | Length preservation of 'substSTysType' indexed by 'WfSTys'.
lenSubstSTysTypeWf :: foreach (c :: Nat) (u :: STy) -> WfSTys sig tvCount ts -> lenSTys (substSTysType c u ts) :~: lenSTys ts
lenSubstSTysTypeWf _ _ WfSTysNil = Refl
lenSubstSTysTypeWf c u (WfSTysCons _ rest) = case lenSubstSTysTypeWf c u rest of Refl -> Refl

-- | Substituting a small type preserves 'WfSTy' while decrementing @tvCount@.
wfSubstSTyType ::
    foreach (c :: Nat) (tvCount :: Nat) (u :: STy) (t :: STy) ->
    LE c tvCount ->
    WfSTy sig tvCount SL0 u ->
    WfSTy sig (Succ tvCount) lvl t ->
    WfSTy sig tvCount lvl (substSTyType c u t)
wfSubstSTyType c tvCount u (STVar x) leC wfu (WfSTVar lt) = case tri x c of
    TriLt ltXC -> case thickLt c x ltXC of
        Refl -> WfSTVar (ltLeTrans ltXC leC)
    TriEq Refl -> case thickEq c of
        Refl -> wfu
    TriGt k Refl leCK -> case thickGt c k leCK of
        Refl -> case lt of LESucc lt' -> WfSTVar lt'
wfSubstSTyType _ _ _ STUnit _ _ WfSTUnit = WfSTUnit
wfSubstSTyType _ _ _ STBool _ _ WfSTBool = WfSTBool
wfSubstSTyType _ _ _ STNat _ _ WfSTNat = WfSTNat
wfSubstSTyType c tvCount u (STProd a b) leC wfu (WfSTProd wa wb) =
    WfSTProd (wfSubstSTyType c tvCount u a leC wfu wa) (wfSubstSTyType c tvCount u b leC wfu wb)
wfSubstSTyType c tvCount u (STArr a b) leC wfu (WfSTArr wa wb) =
    WfSTArr (wfSubstSTyType c tvCount u a leC wfu wa) (wfSubstSTyType c tvCount u b leC wfu wb)
wfSubstSTyType c tvCount u (STAllSize b) leC wfu (WfSTAllSize wb) =
    WfSTAllSize (wfSubstSTyType c tvCount (shiftSTySize Zero u) b leC (wfShiftSTySize Zero wfu) wb)
wfSubstSTyType c tvCount u (STLtArr _ _ b) leC wfu (WfSTLtArr wb) =
    WfSTLtArr (wfSubstSTyType c tvCount u b leC wfu wb)
wfSubstSTyType c tvCount u (STLeArr _ _ b) leC wfu (WfSTLeArr wb) =
    WfSTLeArr (wfSubstSTyType c tvCount u b leC wfu wb)
wfSubstSTyType c tvCount u (STDelayed _ b) leC wfu (WfSTDelayed wb) =
    WfSTDelayed (wfSubstSTyType c tvCount (shiftSTySize Zero u) b leC (wfShiftSTySize Zero wfu) wb)
wfSubstSTyType c tvCount u (STList _ a) leC wfu (WfSTList wa) =
    WfSTList (wfSubstSTyType c tvCount u a leC wfu wa)
wfSubstSTyType c tvCount u (STMu _ _ as) leC wfu (WfSTMu ld eqLen was) =
    WfSTMu ld (case lenSubstSTysTypeWf c u was of Refl -> eqLen) (wfSubstSTysType c tvCount u as leC wfu was)
wfSubstSTyType c tvCount u (STNu _ _ as) leC wfu (WfSTNu ld eqLen was) =
    WfSTNu ld (case lenSubstSTysTypeWf c u was of Refl -> eqLen) (wfSubstSTysType c tvCount u as leC wfu was)
wfSubstSTyType c tvCount u (STAllType b) leC wfu (WfSTAllType wb) =
    WfSTAllType (wfSubstSTyType (Succ c) (Succ tvCount) (shiftSTyType Zero u) b (LESucc leC) (wfShiftSTyType Zero tvCount u wfu) wb)
wfSubstSTyType c tvCount u t leC wfu (WfST0To1 w) =
    WfST0To1 (wfSubstSTyType c tvCount u t leC wfu w)

-- | Pointwise 'wfSubstSTyType'.
wfSubstSTysType ::
    foreach (c :: Nat) (tvCount :: Nat) (u :: STy) (ts :: List STy) ->
    LE c tvCount ->
    WfSTy sig tvCount SL0 u ->
    WfSTys sig (Succ tvCount) ts ->
    WfSTys sig tvCount (substSTysType c u ts)
wfSubstSTysType _ _ _ [] _ _ WfSTysNil = WfSTysNil
wfSubstSTysType c tvCount u (t : ts) leC wfu (WfSTysCons wt wts) =
    WfSTysCons (wfSubstSTyType c tvCount u t leC wfu wt) (wfSubstSTysType c tvCount u ts leC wfu wts)

-- | Lift any 'WfSTy' to 'SL1'.
wfLiftTo1 :: foreach (lvl :: SLevel) -> WfSTy sig tvCount lvl t -> WfSTy sig tvCount SL1 t
wfLiftTo1 SL0 w = WfST0To1 w
wfLiftTo1 SL1 w = w

-- | Well-formedness of 'fixHandleTy' for an 'SL0' recursion body.
wfFixHandleTy :: WfSTy sig tvCount SL0 bodyTy -> WfSTy sig tvCount SL0 (fixHandleTy bodyTy)
wfFixHandleTy wfBody = WfSTAllSize (WfSTLtArr (wfShiftSTySize (Succ Zero) wfBody))

-- | Look up a well-formed payload argument from 'WfSTys'.
wfNthSTy ::
    LTNat x arity ->
    lenSTys args :~: arity ->
    WfSTys sig tvCount args ->
    WfSTy sig tvCount SL0 (nthSTy args x)
wfNthSTy (LESucc LEZero) Refl (WfSTysCons w _) = w
wfNthSTy (LESucc (LESucc lt)) Refl (WfSTysCons _ rest) = wfNthSTy (LESucc lt) Refl rest

-- | Instantiate a 'PosSTy' into a well-formed 'SL0' type.
wfInstPosSTy ::
    foreach (k :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    WfSTys sig tvCount args ->
    PosSTy sig bound sd arity f ->
    WfSTy sig tvCount SL0 (instSTyParams k args s f)
wfInstPosSTy _ _ _ eqLen was (PSTVar lt) = wfNthSTy lt eqLen was
wfInstPosSTy _ _ _ _ _ PSTUnit = WfSTUnit
wfInstPosSTy _ _ _ _ _ PSTBool = WfSTBool
wfInstPosSTy _ _ _ _ _ PSTNat = WfSTNat
wfInstPosSTy k args s eqLen was (PSTProd a b) =
    WfSTProd (wfInstPosSTy k args s eqLen was a) (wfInstPosSTy k args s eqLen was b)
wfInstPosSTy k args s eqLen was (PSTArr a b) =
    case posZeroNoArgs k args s a of
        Refl -> case posZeroNoArgs Zero [] (EFin Size0) a of
            Refl -> WfSTArr (wfInstPosSTy Zero [] (EFin Size0) Refl WfSTysNil a) (wfInstPosSTy k args s eqLen was b)
wfInstPosSTy k args s eqLen was (PSTList _ a) =
    WfSTList (wfInstPosSTy k args s eqLen was a)
wfInstPosSTy k args s eqLen was (PSTMu _ ld _ eqL xs) =
    WfSTMu ld (case lenInstSTysParamsZero k args s xs of Refl -> eqL) (wfInstPosSTys k args s eqLen was xs)
wfInstPosSTy k args s eqLen was (PSTNu _ ld _ eqL xs) =
    WfSTNu ld (case lenInstSTysParamsZero k args s xs of Refl -> eqL) (wfInstPosSTys k args s eqLen was xs)

-- | Pointwise 'wfInstPosSTy'.
wfInstPosSTys ::
    foreach (k :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    WfSTys sig tvCount args ->
    PosSTys sig bound sd arity fs ->
    WfSTys sig tvCount (instSTysParams k args s fs)
wfInstPosSTys _ _ _ _ _ PSTsNil = WfSTysNil
wfInstPosSTys k args s eqLen was (PSTsCons f fs) =
    WfSTysCons (wfInstPosSTy k args s eqLen was f) (wfInstPosSTys k args s eqLen was fs)

-- | Extract 'WfSTy' components of 'STProd'.
wfExtractProd :: WfSTy sig tvCount SL0 (STProd a b) -> Tuple2 (WfSTy sig tvCount SL0 a) (WfSTy sig tvCount SL0 b)
wfExtractProd (WfSTProd wa wb) = (wa, wb)

-- | Extract 'WfSTy' components of 'STArr'.
wfExtractArr :: WfSTy sig tvCount lvl (STArr a b) -> Tuple2 (WfSTy sig tvCount SL0 a) (WfSTy sig tvCount lvl b)
wfExtractArr (WfSTArr wa wb) = (wa, wb)
wfExtractArr (WfST0To1 (WfSTArr wa wb)) = (wa, WfST0To1 wb)

-- | Extract 'WfSTy' body of 'STAllSize'.
wfExtractAllSize :: WfSTy sig tvCount lvl (STAllSize b) -> WfSTy sig tvCount lvl b
wfExtractAllSize (WfSTAllSize wb) = wb
wfExtractAllSize (WfST0To1 (WfSTAllSize wb)) = WfST0To1 wb

-- | Extract 'WfSTy' body of 'STLtArr'.
wfExtractLtArr :: WfSTy sig tvCount lvl (STLtArr i s b) -> WfSTy sig tvCount lvl b
wfExtractLtArr (WfSTLtArr wb) = wb
wfExtractLtArr (WfST0To1 (WfSTLtArr wb)) = WfST0To1 wb

-- | Extract 'WfSTy' body of 'STLeArr'.
wfExtractLeArr :: WfSTy sig tvCount lvl (STLeArr s1 s2 b) -> WfSTy sig tvCount lvl b
wfExtractLeArr (WfSTLeArr wb) = wb
wfExtractLeArr (WfST0To1 (WfSTLeArr wb)) = WfST0To1 wb

-- | Extract 'WfSTy' body of 'STDelayed'.
wfExtractDelayed :: WfSTy sig tvCount SL0 (STDelayed s b) -> WfSTy sig tvCount SL0 b
wfExtractDelayed (WfSTDelayed wb) = wb

-- | Extract 'WfSTy' element of 'STList'.
wfExtractList :: WfSTy sig tvCount SL0 (STList s a) -> WfSTy sig tvCount SL0 a
wfExtractList (WfSTList wa) = wa

-- | Extract 'WfSTy' body of 'STAllType'.
wfExtractAllType :: WfSTy sig tvCount SL1 (STAllType b) -> WfSTy sig (Succ tvCount) SL1 b
wfExtractAllType (WfSTAllType wb) = wb
wfExtractAllType (WfST0To1 w) = case w of {}

-- | Pointwise 'SL1' well-formedness of a typing context @g@.
type WfCtx :: SSig -> Nat -> STyCtx -> Type
data WfCtx sig tvCount g where
    WfCtxNil :: WfCtx sig tvCount []
    WfCtxCons :: WfSTy sig tvCount SL1 a -> WfCtx sig tvCount g -> WfCtx sig tvCount (a : g)

-- | Size shifting preserves 'WfCtx'.
wfCtxShift :: foreach (c :: Nat) -> WfCtx sig tvCount g -> WfCtx sig tvCount (shiftSTysSize c g)
wfCtxShift _ WfCtxNil = WfCtxNil
wfCtxShift c (WfCtxCons w rest) = WfCtxCons (wfShiftSTySize c w) (wfCtxShift c rest)

-- | Type shifting preserves 'WfCtx'.
wfCtxShiftType :: foreach (c :: Nat) (tvCount :: Nat) (g :: STyCtx) -> WfCtx sig tvCount g -> WfCtx sig (Succ tvCount) (shiftSTysType c g)
wfCtxShiftType _ _ [] WfCtxNil = WfCtxNil
wfCtxShiftType c tvCount (a : g) (WfCtxCons w rest) =
    WfCtxCons (wfShiftSTyType c tvCount a w) (wfCtxShiftType c tvCount g rest)

-- | Every well-typed sized expression has a well-formed type at its 'SLevel'.
shasTypeWf ::
    foreach (tvCount :: Nat) (g :: STyCtx) (lvl :: SLevel) (a :: STy) ->
    WfCtx sig tvCount g ->
    SHasType sig sctx tvCount g lvl e a ->
    WfSTy sig tvCount lvl a
shasTypeWf tvCount g lvl a wg deriv = case deriv of
    STyVar _ wf -> wf
    STySubLevel d -> WfST0To1 (shasTypeWf tvCount g SL0 a wg d)
    STyUnit -> WfSTUnit
    STyBool -> WfSTBool
    STyIf _ dt _ -> shasTypeWf tvCount g lvl a wg dt
    STyZero -> WfSTNat
    STySucc _ -> WfSTNat
    STyNatCase _ dz _ -> shasTypeWf tvCount g lvl a wg dz
    STyPair da db -> case a of
        STProd ta tb -> WfSTProd (shasTypeWf tvCount g SL0 ta wg da) (shasTypeWf tvCount g SL0 tb wg db)
    STyFst tb dp -> case wfExtractProd (shasTypeWf tvCount g SL0 (STProd a tb) wg dp) of
        (wa, _) -> wa
    STySnd ta dp -> case wfExtractProd (shasTypeWf tvCount g SL0 (STProd ta a) wg dp) of
        (_, wb) -> wb
    STyLam wfa db -> case a of
        STArr ta tb -> WfSTArr wfa (shasTypeWf tvCount (ta : g) lvl tb (WfCtxCons (WfST0To1 wfa) wg) db)
    STyApp ta df _ -> case wfExtractArr (shasTypeWf tvCount g lvl (STArr ta a) wg df) of
        (_, wb) -> wb
    STyLet lvl1 ta de db ->
        let wa = shasTypeWf tvCount g lvl1 ta wg de
         in shasTypeWf tvCount (ta : g) lvl a (WfCtxCons (wfLiftTo1 lvl1 wa) wg) db
    STySLam db -> case a of
        STAllSize b -> WfSTAllSize (shasTypeWf tvCount (shiftSTysSize Zero g) lvl b (wfCtxShift Zero wg) db)
    STySApp b r df ->
        wfSubstSTySize Zero r (wfExtractAllSize (shasTypeWf tvCount g lvl (STAllSize b) wg df))
    STyLtLam db -> case a of
        STLtArr _ _ b -> WfSTLtArr (shasTypeWf tvCount g lvl b wg db)
    STyLtApp i s _ df ->
        wfExtractLtArr (shasTypeWf tvCount g lvl (STLtArr i s a) wg df)
    STyLeLam db -> case a of
        STLeArr _ _ b -> WfSTLeArr (shasTypeWf tvCount g lvl b wg db)
    STyLeApp s1 s2 _ df ->
        wfExtractLeArr (shasTypeWf tvCount g lvl (STLeArr s1 s2 a) wg df)
    STyDelay db -> case a of
        STDelayed _ b -> WfSTDelayed (shasTypeWf tvCount (shiftSTysSize Zero g) SL0 b (wfCtxShift Zero wg) db)
    STyForce s b j _ de ->
        wfSubstSTySize Zero j (wfExtractDelayed (shasTypeWf tvCount g SL0 (STDelayed s b) wg de))
    STyNil wfa -> WfSTList wfa
    STyCons _ _ dx _ -> case a of
        STList _ ta -> WfSTList (shasTypeWf tvCount g SL0 ta wg dx)
    STyListCase _ _ _ dNil _ -> shasTypeWf tvCount g lvl a wg dNil
    STyConMu ld _ eqLen was _ _ _ -> WfSTMu ld eqLen was
    STyCaseMu _ _ _ _ _ _ wfr _ _ -> wfr
    STyConNu ld _ eqLen was _ -> WfSTNu ld eqLen was
    STyCaseNu _ _ _ _ _ _ wfr _ _ -> wfr
    STyCoerceSize _ _ wfb _ -> wfb
    STyCloseCo ld eqLen was _ -> WfSTNu ld eqLen was
    STyAbsurdSize _ _ wfa -> wfa
    STyFixSize wfBody _ -> WfSTAllSize wfBody
    STyTLam db -> case a of
        STAllType b -> WfSTAllType (shasTypeWf (Succ tvCount) (shiftSTysType Zero g) SL1 b (wfCtxShiftType Zero tvCount g wg) db)
    STyTApp b u wfu df ->
        wfSubstSTyType Zero tvCount u b LEZero wfu (wfExtractAllType (shasTypeWf tvCount g SL1 (STAllType b) wg df))

--------------------------------------------------------------------------------
-- Layer A (part 2): Red0 / Red1 shift and substitution invariance
--------------------------------------------------------------------------------

{- | Forward size-shift invariance of 'Red0'.
| Structural size of a sized type (invariant under size shifting).
-}
stySize :: STy -> Nat
stySize (STVar _) = Zero
stySize STUnit = Zero
stySize STBool = Zero
stySize STNat = Zero
stySize (STProd a b) = Succ (plusN (stySize a) (stySize b))
stySize (STArr a b) = Succ (plusN (stySize a) (stySize b))
stySize (STAllSize b) = Succ (stySize b)
stySize (STLtArr _ _ b) = Succ (stySize b)
stySize (STLeArr _ _ b) = Succ (stySize b)
stySize (STDelayed _ b) = Succ (stySize b)
stySize (STList _ a) = Succ (stySize a)
stySize (STMu _ _ as) = Succ (stysSize as)
stySize (STNu _ _ as) = Succ (stysSize as)
stySize (STAllType b) = Succ (stySize b)

-- | Structural size of a sized type list (invariant under size shifting).
stysSize :: List STy -> Nat
stysSize [] = Zero
stysSize (a : as) = Succ (plusN (stySize a) (stysSize as))

-- | Size shifting preserves 'stySize'.
stySizeShift :: foreach (c :: Nat) (t :: STy) -> stySize (shiftSTySize c t) :~: stySize t
stySizeShift _ (STVar _) = Refl
stySizeShift _ STUnit = Refl
stySizeShift _ STBool = Refl
stySizeShift _ STNat = Refl
stySizeShift c (STProd a b) = case stySizeShift c a of
    Refl -> case stySizeShift c b of Refl -> Refl
stySizeShift c (STArr a b) = case stySizeShift c a of
    Refl -> case stySizeShift c b of Refl -> Refl
stySizeShift c (STAllSize b) = case stySizeShift (Succ c) b of Refl -> Refl
stySizeShift c (STLtArr _ _ b) = case stySizeShift c b of Refl -> Refl
stySizeShift c (STLeArr _ _ b) = case stySizeShift c b of Refl -> Refl
stySizeShift c (STDelayed _ b) = case stySizeShift (Succ c) b of Refl -> Refl
stySizeShift c (STList _ a) = case stySizeShift c a of Refl -> Refl
stySizeShift c (STMu _ _ as) = case stysSizeShift c as of Refl -> Refl
stySizeShift c (STNu _ _ as) = case stysSizeShift c as of Refl -> Refl
stySizeShift c (STAllType b) = case stySizeShift c b of Refl -> Refl

-- | Size shifting preserves 'stysSize'.
stysSizeShift :: foreach (c :: Nat) (ts :: List STy) -> stysSize (shiftSTysSize c ts) :~: stysSize ts
stysSizeShift _ [] = Refl
stysSizeShift c (a : as) = case stySizeShift c a of
    Refl -> case stysSizeShift c as of Refl -> Refl

-- | Iterated zero-cutoff size shifting preserves 'stySize'.
stySizeShiftN :: foreach (k :: Nat) (t :: STy) -> stySize (shiftSTySizeN k t) :~: stySize t
stySizeShiftN Zero _ = Refl
stySizeShiftN (Succ k) t = case stySizeShift Zero (shiftSTySizeN k t) of
    Refl -> stySizeShiftN k t

-- | Fuel-bounded forward size-shift invariance of 'Red0'.
red0ShiftFwdFuel ::
    forall e.
    foreach (fuel :: Nat) ->
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    LE (stySize t) fuel ->
    WfSTy sig Zero SL0 t ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    Red0 sig t rho e ->
    Red0 sig (shiftSTySize c t) (insertNat c v rho) e
red0ShiftFwdFuel _ _ _ (STVar _) _ (WfSTVar lt) _ _ _ _ = case notLtZero lt of {}
red0ShiftFwdFuel _ _ _ STUnit _ WfSTUnit _ _ _ r = redUnitCast r
red0ShiftFwdFuel _ _ _ STBool _ WfSTBool _ _ _ r = redBoolCast r
red0ShiftFwdFuel _ _ _ STNat _ WfSTNat _ _ _ r = redNatCast r
red0ShiftFwdFuel fuel sig ws (STProd a b) leF (WfSTProd wa wb) c v rho (MkRedProd ea eb st ra rb) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' ->
                MkRedProd
                    ea
                    eb
                    st
                    (red0ShiftFwdFuel fuel' sig ws a (leTrans (lePlusL (stySize a) (stySize b)) leF') wa c v rho ra)
                    (red0ShiftFwdFuel fuel' sig ws b (leTrans (lePlusR (stySize a) (stySize b)) leF') wb c v rho rb)
red0ShiftFwdFuel fuel sig ws (STArr a b) leF (WfSTArr wa wb) c v rho (MkRedArr norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' ->
                MkRedArr
                    norm
                    ( \x rx ->
                        red0ShiftFwdFuel
                            fuel'
                            sig
                            ws
                            b
                            (leTrans (lePlusR (stySize a) (stySize b)) leF')
                            wb
                            c
                            v
                            rho
                            (fn x (red0ShiftBwdFuel fuel' sig ws a (leTrans (lePlusL (stySize a) (stySize b)) leF') wa c v rho rx))
                    )
red0ShiftFwdFuel fuel sig ws (STAllSize b) leF (WfSTAllSize wb) c v rho (MkRedAllSize norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> MkRedAllSize norm (\m -> red0ShiftFwdFuel fuel' sig ws b leF' wb (Succ c) v (m : rho) (fn m))
red0ShiftFwdFuel fuel sig ws (STLtArr i s b) leF (WfSTLtArr wb) c v rho (MkRedLtArr norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalSizeShift c v rho i of
                Refl -> case evalExtSizeShift c v rho s of
                    Refl -> MkRedLtArr norm (\lt -> red0ShiftFwdFuel fuel' sig ws b leF' wb c v rho (fn lt))
red0ShiftFwdFuel fuel sig ws (STLeArr s1 s2 b) leF (WfSTLeArr wb) c v rho (MkRedLeArr norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s1 of
                Refl -> case evalExtSizeShift c v rho s2 of
                    Refl -> MkRedLeArr norm (\le -> red0ShiftFwdFuel fuel' sig ws b leF' wb c v rho (fn le))
red0ShiftFwdFuel fuel sig ws (STDelayed s b) leF (WfSTDelayed wb) c v rho (MkRedDelay norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s of
                Refl -> MkRedDelay norm (\m lt -> red0ShiftFwdFuel fuel' sig ws b leF' wb (Succ c) v (m : rho) (fn m lt))
red0ShiftFwdFuel fuel sig ws (STList s a) leF (WfSTList wa) c v rho (MkSListVal sl) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s of
                Refl -> MkSListVal (mapSListOrd (evalExtSize rho s) (natInfLERefl (evalExtSize rho s)) (\rx -> red0ShiftFwdFuel fuel' sig ws a leF' wa c v rho rx) sl)
red0ShiftFwdFuel fuel sig ws (STMu d s as) leF (WfSTMu ld eqLen was) c v rho (MkMuVal mv) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons ->
                            let pr = red0ShiftFwdPayloadFuel fuel' sig ws as leF' was c v rho
                                rel =
                                    muDeclEnvMap
                                        sig
                                        ws
                                        (lenSSig sig)
                                        d
                                        (ltToLe (lookupLtLen ld))
                                        as
                                        (shiftSTysSize c as)
                                        eqLen
                                        rho
                                        (insertNat c v rho)
                                        pr
                                        (lookupDeclCons sig d)
                                        wfCons
                             in MkMuVal (mapMuValOrd (evalExtSize rho s) rel (natInfLERefl (evalExtSize rho s)) mv)
red0ShiftFwdFuel fuel sig ws (STNu d s as) leF (WfSTNu ld eqLen was) c v rho (MkNuVal nv) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons ->
                            let pr = red0ShiftFwdPayloadFuel fuel' sig ws as leF' was c v rho
                                rel =
                                    nuDeclEnvMapEq
                                        sig
                                        ws
                                        (lenSSig sig)
                                        d
                                        (ltToLe (lookupLtLen ld))
                                        as
                                        (shiftSTysSize c as)
                                        eqLen
                                        rho
                                        (insertNat c v rho)
                                        pr
                                        (lookupDeclCons sig d)
                                        wfCons
                             in MkNuVal (mapNuValOrdEq (evalExtSize rho s) rel nv)

-- | Fuel-bounded backward size-shift invariance of 'Red0'.
red0ShiftBwdFuel ::
    forall e.
    foreach (fuel :: Nat) ->
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    LE (stySize t) fuel ->
    WfSTy sig Zero SL0 t ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    Red0 sig (shiftSTySize c t) (insertNat c v rho) e ->
    Red0 sig t rho e
red0ShiftBwdFuel _ _ _ (STVar _) _ (WfSTVar lt) _ _ _ _ = case notLtZero lt of {}
red0ShiftBwdFuel _ _ _ STUnit _ WfSTUnit _ _ _ r = redUnitCast r
red0ShiftBwdFuel _ _ _ STBool _ WfSTBool _ _ _ r = redBoolCast r
red0ShiftBwdFuel _ _ _ STNat _ WfSTNat _ _ _ r = redNatCast r
red0ShiftBwdFuel fuel sig ws (STProd a b) leF (WfSTProd wa wb) c v rho (MkRedProd ea eb st ra rb) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' ->
                MkRedProd
                    ea
                    eb
                    st
                    (red0ShiftBwdFuel fuel' sig ws a (leTrans (lePlusL (stySize a) (stySize b)) leF') wa c v rho ra)
                    (red0ShiftBwdFuel fuel' sig ws b (leTrans (lePlusR (stySize a) (stySize b)) leF') wb c v rho rb)
red0ShiftBwdFuel fuel sig ws (STArr a b) leF (WfSTArr wa wb) c v rho (MkRedArr norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' ->
                MkRedArr
                    norm
                    ( \x rx ->
                        red0ShiftBwdFuel
                            fuel'
                            sig
                            ws
                            b
                            (leTrans (lePlusR (stySize a) (stySize b)) leF')
                            wb
                            c
                            v
                            rho
                            (fn x (red0ShiftFwdFuel fuel' sig ws a (leTrans (lePlusL (stySize a) (stySize b)) leF') wa c v rho rx))
                    )
red0ShiftBwdFuel fuel sig ws (STAllSize b) leF (WfSTAllSize wb) c v rho (MkRedAllSize norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> MkRedAllSize norm (\m -> red0ShiftBwdFuel fuel' sig ws b leF' wb (Succ c) v (m : rho) (fn m))
red0ShiftBwdFuel fuel sig ws (STLtArr i s b) leF (WfSTLtArr wb) c v rho (MkRedLtArr norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalSizeShift c v rho i of
                Refl -> case evalExtSizeShift c v rho s of
                    Refl -> MkRedLtArr norm (\lt -> red0ShiftBwdFuel fuel' sig ws b leF' wb c v rho (fn lt))
red0ShiftBwdFuel fuel sig ws (STLeArr s1 s2 b) leF (WfSTLeArr wb) c v rho (MkRedLeArr norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s1 of
                Refl -> case evalExtSizeShift c v rho s2 of
                    Refl -> MkRedLeArr norm (\le -> red0ShiftBwdFuel fuel' sig ws b leF' wb c v rho (fn le))
red0ShiftBwdFuel fuel sig ws (STDelayed s b) leF (WfSTDelayed wb) c v rho (MkRedDelay norm fn) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s of
                Refl -> MkRedDelay norm (\m lt -> red0ShiftBwdFuel fuel' sig ws b leF' wb (Succ c) v (m : rho) (fn m lt))
red0ShiftBwdFuel fuel sig ws (STList s a) leF (WfSTList wa) c v rho (MkSListVal sl) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s of
                Refl -> MkSListVal (mapSListOrd (evalExtSize rho s) (natInfLERefl (evalExtSize rho s)) (\rx -> red0ShiftBwdFuel fuel' sig ws a leF' wa c v rho rx) sl)
red0ShiftBwdFuel fuel sig ws (STMu d s as) leF (WfSTMu ld eqLen was) c v rho (MkMuVal mv) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons ->
                            let eqLen' = case lenShiftSTysSizeRaw c as of Refl -> eqLen
                                pr = red0ShiftBwdPayloadFuel fuel' sig ws as leF' was c v rho
                                rel =
                                    muDeclEnvMap
                                        sig
                                        ws
                                        (lenSSig sig)
                                        d
                                        (ltToLe (lookupLtLen ld))
                                        (shiftSTysSize c as)
                                        as
                                        eqLen'
                                        (insertNat c v rho)
                                        rho
                                        pr
                                        (lookupDeclCons sig d)
                                        wfCons
                             in MkMuVal (mapMuValOrd (evalExtSize rho s) rel (natInfLERefl (evalExtSize rho s)) mv)
red0ShiftBwdFuel fuel sig ws (STNu d s as) leF (WfSTNu ld eqLen was) c v rho (MkNuVal nv) =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' -> case evalExtSizeShift c v rho s of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons ->
                            let eqLen' = case lenShiftSTysSizeRaw c as of Refl -> eqLen
                                pr = red0ShiftBwdPayloadFuel fuel' sig ws as leF' was c v rho
                                rel =
                                    nuDeclEnvMapEq
                                        sig
                                        ws
                                        (lenSSig sig)
                                        d
                                        (ltToLe (lookupLtLen ld))
                                        (shiftSTysSize c as)
                                        as
                                        eqLen'
                                        (insertNat c v rho)
                                        rho
                                        pr
                                        (lookupDeclCons sig d)
                                        wfCons
                             in MkNuVal (mapNuValOrdEq (evalExtSize rho s) rel nv)

-- | Fuel-bounded forward-shift 'PayloadRel'.
red0ShiftFwdPayloadFuel ::
    foreach (fuel :: Nat) ->
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (as :: List STy) ->
    LE (stysSize as) fuel ->
    WfSTys sig Zero as ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    PayloadRel sig as (shiftSTysSize c as) rho (insertNat c v rho)
red0ShiftFwdPayloadFuel _ _ _ [] _ WfSTysNil _ _ _ = PRNil
red0ShiftFwdPayloadFuel fuel sig ws (a : as) leF (WfSTysCons wa was) c v rho =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' ->
                PRCons
                    ( \pre r ->
                        case appendInsertNat pre c v rho of
                            Refl -> case shiftNShiftSTySize (lenEnv pre) c a of
                                Refl -> case stySizeShiftN (lenEnv pre) a of
                                    Refl ->
                                        red0ShiftFwdFuel
                                            fuel'
                                            sig
                                            ws
                                            (shiftSTySizeN (lenEnv pre) a)
                                            (leTrans (lePlusL (stySize a) (stysSize as)) leF')
                                            (wfShiftSTySizeN (lenEnv pre) wa)
                                            (plusN (lenEnv pre) c)
                                            v
                                            (appendEnv pre rho)
                                            r
                    )
                    (red0ShiftFwdPayloadFuel fuel' sig ws as (leTrans (lePlusR (stySize a) (stysSize as)) leF') was c v rho)

-- | Fuel-bounded backward-shift 'PayloadRel'.
red0ShiftBwdPayloadFuel ::
    foreach (fuel :: Nat) ->
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (as :: List STy) ->
    LE (stysSize as) fuel ->
    WfSTys sig Zero as ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    PayloadRel sig (shiftSTysSize c as) as (insertNat c v rho) rho
red0ShiftBwdPayloadFuel _ _ _ [] _ WfSTysNil _ _ _ = PRNil
red0ShiftBwdPayloadFuel fuel sig ws (a : as) leF (WfSTysCons wa was) c v rho =
    case fuel of
        Zero -> case leF of {}
        Succ fuel' -> case leF of
            LESucc leF' ->
                PRCons
                    ( \pre r ->
                        case appendInsertNat pre c v rho of
                            Refl -> case shiftNShiftSTySize (lenEnv pre) c a of
                                Refl -> case stySizeShiftN (lenEnv pre) a of
                                    Refl ->
                                        red0ShiftBwdFuel
                                            fuel'
                                            sig
                                            ws
                                            (shiftSTySizeN (lenEnv pre) a)
                                            (leTrans (lePlusL (stySize a) (stysSize as)) leF')
                                            (wfShiftSTySizeN (lenEnv pre) wa)
                                            (plusN (lenEnv pre) c)
                                            v
                                            (appendEnv pre rho)
                                            r
                    )
                    (red0ShiftBwdPayloadFuel fuel' sig ws as (leTrans (lePlusR (stySize a) (stysSize as)) leF') was c v rho)

-- | Forward size-shift invariance of 'Red0'.
red0ShiftFwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL0 t ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    Red0 sig t rho e ->
    Red0 sig (shiftSTySize c t) (insertNat c v rho) e
red0ShiftFwd sig ws t wt c v rho r = red0ShiftFwdFuel (stySize t) sig ws t (leRefl (stySize t)) wt c v rho r

-- | Backward size-shift invariance of 'Red0'.
red0ShiftBwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL0 t ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    Red0 sig (shiftSTySize c t) (insertNat c v rho) e ->
    Red0 sig t rho e
red0ShiftBwd sig ws t wt c v rho r = red0ShiftBwdFuel (stySize t) sig ws t (leRefl (stySize t)) wt c v rho r

-- | Build forward-shift 'PayloadRel'.
red0ShiftFwdPayload ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (as :: List STy) ->
    WfSTys sig Zero as ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    PayloadRel sig as (shiftSTysSize c as) rho (insertNat c v rho)
red0ShiftFwdPayload sig ws as was c v rho =
    red0ShiftFwdPayloadFuel (stysSize as) sig ws as (leRefl (stysSize as)) was c v rho

-- | Build backward-shift 'PayloadRel'.
red0ShiftBwdPayload ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (as :: List STy) ->
    WfSTys sig Zero as ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    PayloadRel sig (shiftSTysSize c as) as (insertNat c v rho) rho
red0ShiftBwdPayload sig ws as was c v rho =
    red0ShiftBwdPayloadFuel (stysSize as) sig ws as (leRefl (stysSize as)) was c v rho

-- | Iterated forward shift across a prefix 'SizeEnv'.
red0ShiftNFwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL0 t ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    Red0 sig t rho e ->
    Red0 sig (shiftSTySizeN (lenEnv pre) t) (appendEnv pre rho) e
red0ShiftNFwd _ _ _ _ [] _ r = r
red0ShiftNFwd sig ws t wt (m : pre) rho r =
    red0ShiftFwd
        sig
        ws
        (shiftSTySizeN (lenEnv pre) t)
        (wfShiftSTySizeN (lenEnv pre) wt)
        Zero
        m
        (appendEnv pre rho)
        (red0ShiftNFwd sig ws t wt pre rho r)

-- | Iterated backward shift across a prefix 'SizeEnv'.
red0ShiftNBwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL0 t ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    Red0 sig (shiftSTySizeN (lenEnv pre) t) (appendEnv pre rho) e ->
    Red0 sig t rho e
red0ShiftNBwd _ _ _ _ [] _ r = r
red0ShiftNBwd sig ws t wt (m : pre) rho r =
    red0ShiftNBwd
        sig
        ws
        t
        wt
        pre
        rho
        ( red0ShiftBwd
            sig
            ws
            (shiftSTySizeN (lenEnv pre) t)
            (wfShiftSTySizeN (lenEnv pre) wt)
            Zero
            m
            (appendEnv pre rho)
            r
        )

-- | Lift a plain 'Red0' morphism on well-formed 'SL0' types to a prefix-polymorphic 'PayloadRel' entry.
mkPayloadRelCons ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (a1 :: STy) (a2 :: STy) ->
    WfSTy sig Zero SL0 a1 ->
    WfSTy sig Zero SL0 a2 ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    (forall (e :: SExpr). Red0 sig a1 rho1 e -> Red0 sig a2 rho2 e) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    PayloadRel sig (a1 : as1) (a2 : as2) rho1 rho2
mkPayloadRelCons sig ws a1 a2 wa1 wa2 rho1 rho2 f rest =
    PRCons
        (\pre r -> red0ShiftNFwd sig ws a2 wa2 pre rho2 (f (red0ShiftNBwd sig ws a1 wa1 pre rho1 r)))
        rest

-- | Forward size-substitution invariance of 'Red0'.
red0SubstFwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL0 t ->
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) ->
    Red0 sig t (insertNat c (evalSize rho r) rho) e ->
    Red0 sig (substSTySize c r t) rho e
red0SubstFwd _ _ _ (WfSTVar lt) _ _ _ _ = case notLtZero lt of {}
red0SubstFwd _ _ STUnit WfSTUnit _ _ _ x = redUnitCast x
red0SubstFwd _ _ STBool WfSTBool _ _ _ x = redBoolCast x
red0SubstFwd _ _ STNat WfSTNat _ _ _ x = redNatCast x
red0SubstFwd sig ws (STProd a b) (WfSTProd wa wb) c r rho (MkRedProd ea eb st ra rb) =
    MkRedProd ea eb st (red0SubstFwd sig ws a wa c r rho ra) (red0SubstFwd sig ws b wb c r rho rb)
red0SubstFwd sig ws (STArr a b) (WfSTArr wa wb) c r rho (MkRedArr norm fn) =
    MkRedArr norm (\x rx -> red0SubstFwd sig ws b wb c r rho (fn x (red0SubstBwd sig ws a wa c r rho rx)))
red0SubstFwd sig ws (STAllSize b) (WfSTAllSize wb) c r rho (MkRedAllSize norm fn) =
    MkRedAllSize
        norm
        ( \m -> case evalSizeShift Zero m rho r of
            Refl -> red0SubstFwd sig ws b wb (Succ c) (shiftSize Zero r) (m : rho) (fn m)
        )
red0SubstFwd sig ws (STLtArr i s b) (WfSTLtArr wb) c r rho (MkRedLtArr norm fn) =
    case evalSizeSubstAt c r rho i of
        Refl -> case evalExtSizeSubstAt c r rho s of
            Refl -> MkRedLtArr norm (\lt -> red0SubstFwd sig ws b wb c r rho (fn lt))
red0SubstFwd sig ws (STLeArr s1 s2 b) (WfSTLeArr wb) c r rho (MkRedLeArr norm fn) =
    case evalExtSizeSubstAt c r rho s1 of
        Refl -> case evalExtSizeSubstAt c r rho s2 of
            Refl -> MkRedLeArr norm (\le -> red0SubstFwd sig ws b wb c r rho (fn le))
red0SubstFwd sig ws (STDelayed s b) (WfSTDelayed wb) c r rho (MkRedDelay norm fn) =
    case evalExtSizeSubstAt c r rho s of
        Refl ->
            MkRedDelay
                norm
                ( \m lt -> case evalSizeShift Zero m rho r of
                    Refl -> red0SubstFwd sig ws b wb (Succ c) (shiftSize Zero r) (m : rho) (fn m lt)
                )
red0SubstFwd sig ws (STList s a) (WfSTList wa) c r rho (MkSListVal sl) =
    case evalExtSizeSubstAt c r rho s of
        Refl ->
            MkSListVal
                ( mapSListOrd
                    (evalExtSize rho (substExtSize c r s))
                    (natInfLERefl (evalExtSize rho (substExtSize c r s)))
                    (\rx -> red0SubstFwd sig ws a wa c r rho rx)
                    sl
                )
red0SubstFwd sig ws (STMu d s as) (WfSTMu ld eqLen was) c r rho (MkMuVal mv) =
    case evalExtSizeSubstAt c r rho s of
        Refl -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons ->
                    let pr = red0SubstFwdPayload sig ws as was c r rho
                        rel =
                            muDeclEnvMap
                                sig
                                ws
                                (lenSSig sig)
                                d
                                (ltToLe (lookupLtLen ld))
                                as
                                (substSTysSize c r as)
                                eqLen
                                (insertNat c (evalSize rho r) rho)
                                rho
                                pr
                                (lookupDeclCons sig d)
                                wfCons
                     in MkMuVal (mapMuValOrd (evalExtSize rho (substExtSize c r s)) rel (natInfLERefl (evalExtSize rho (substExtSize c r s))) mv)
red0SubstFwd sig ws (STNu d s as) (WfSTNu ld eqLen was) c r rho (MkNuVal nv) =
    case evalExtSizeSubstAt c r rho s of
        Refl -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons ->
                    let pr = red0SubstFwdPayload sig ws as was c r rho
                        rel =
                            nuDeclEnvMapEq
                                sig
                                ws
                                (lenSSig sig)
                                d
                                (ltToLe (lookupLtLen ld))
                                as
                                (substSTysSize c r as)
                                eqLen
                                (insertNat c (evalSize rho r) rho)
                                rho
                                pr
                                (lookupDeclCons sig d)
                                wfCons
                     in MkNuVal (mapNuValOrdEq (evalExtSize rho (substExtSize c r s)) rel nv)

-- | Backward size-substitution invariance of 'Red0'.
red0SubstBwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL0 t ->
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) ->
    Red0 sig (substSTySize c r t) rho e ->
    Red0 sig t (insertNat c (evalSize rho r) rho) e
red0SubstBwd _ _ _ (WfSTVar lt) _ _ _ _ = case notLtZero lt of {}
red0SubstBwd _ _ STUnit WfSTUnit _ _ _ x = redUnitCast x
red0SubstBwd _ _ STBool WfSTBool _ _ _ x = redBoolCast x
red0SubstBwd _ _ STNat WfSTNat _ _ _ x = redNatCast x
red0SubstBwd sig ws (STProd a b) (WfSTProd wa wb) c r rho (MkRedProd ea eb st ra rb) =
    MkRedProd ea eb st (red0SubstBwd sig ws a wa c r rho ra) (red0SubstBwd sig ws b wb c r rho rb)
red0SubstBwd sig ws (STArr a b) (WfSTArr wa wb) c r rho (MkRedArr norm fn) =
    MkRedArr norm (\x rx -> red0SubstBwd sig ws b wb c r rho (fn x (red0SubstFwd sig ws a wa c r rho rx)))
red0SubstBwd sig ws (STAllSize b) (WfSTAllSize wb) c r rho (MkRedAllSize norm fn) =
    MkRedAllSize
        norm
        ( \m -> case evalSizeShift Zero m rho r of
            Refl -> red0SubstBwd sig ws b wb (Succ c) (shiftSize Zero r) (m : rho) (fn m)
        )
red0SubstBwd sig ws (STLtArr i s b) (WfSTLtArr wb) c r rho (MkRedLtArr norm fn) =
    case evalSizeSubstAt c r rho i of
        Refl -> case evalExtSizeSubstAt c r rho s of
            Refl -> MkRedLtArr norm (\lt -> red0SubstBwd sig ws b wb c r rho (fn lt))
red0SubstBwd sig ws (STLeArr s1 s2 b) (WfSTLeArr wb) c r rho (MkRedLeArr norm fn) =
    case evalExtSizeSubstAt c r rho s1 of
        Refl -> case evalExtSizeSubstAt c r rho s2 of
            Refl -> MkRedLeArr norm (\le -> red0SubstBwd sig ws b wb c r rho (fn le))
red0SubstBwd sig ws (STDelayed s b) (WfSTDelayed wb) c r rho (MkRedDelay norm fn) =
    case evalExtSizeSubstAt c r rho s of
        Refl ->
            MkRedDelay
                norm
                ( \m lt -> case evalSizeShift Zero m rho r of
                    Refl -> red0SubstBwd sig ws b wb (Succ c) (shiftSize Zero r) (m : rho) (fn m lt)
                )
red0SubstBwd sig ws (STList s a) (WfSTList wa) c r rho (MkSListVal sl) =
    case evalExtSizeSubstAt c r rho s of
        Refl ->
            MkSListVal
                ( mapSListOrd
                    (evalExtSize rho (substExtSize c r s))
                    (natInfLERefl (evalExtSize rho (substExtSize c r s)))
                    (\rx -> red0SubstBwd sig ws a wa c r rho rx)
                    sl
                )
red0SubstBwd sig ws (STMu d s as) (WfSTMu ld eqLen was) c r rho (MkMuVal mv) =
    case evalExtSizeSubstAt c r rho s of
        Refl -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons ->
                    let eqLen' = case lenSubstSTysSizeRaw c r as of Refl -> eqLen
                        pr = red0SubstBwdPayload sig ws as was c r rho
                        rel =
                            muDeclEnvMap
                                sig
                                ws
                                (lenSSig sig)
                                d
                                (ltToLe (lookupLtLen ld))
                                (substSTysSize c r as)
                                as
                                eqLen'
                                rho
                                (insertNat c (evalSize rho r) rho)
                                pr
                                (lookupDeclCons sig d)
                                wfCons
                     in MkMuVal (mapMuValOrd (evalExtSize rho (substExtSize c r s)) rel (natInfLERefl (evalExtSize rho (substExtSize c r s))) mv)
red0SubstBwd sig ws (STNu d s as) (WfSTNu ld eqLen was) c r rho (MkNuVal nv) =
    case evalExtSizeSubstAt c r rho s of
        Refl -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons ->
                    let eqLen' = case lenSubstSTysSizeRaw c r as of Refl -> eqLen
                        pr = red0SubstBwdPayload sig ws as was c r rho
                        rel =
                            nuDeclEnvMapEq
                                sig
                                ws
                                (lenSSig sig)
                                d
                                (ltToLe (lookupLtLen ld))
                                (substSTysSize c r as)
                                as
                                eqLen'
                                rho
                                (insertNat c (evalSize rho r) rho)
                                pr
                                (lookupDeclCons sig d)
                                wfCons
                     in MkNuVal (mapNuValOrdEq (evalExtSize rho (substExtSize c r s)) rel nv)

-- | Build forward-substitution 'PayloadRel'.
red0SubstFwdPayload ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (as :: List STy) ->
    WfSTys sig Zero as ->
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) ->
    PayloadRel sig as (substSTysSize c r as) (insertNat c (evalSize rho r) rho) rho
red0SubstFwdPayload _ _ [] WfSTysNil _ _ _ = PRNil
red0SubstFwdPayload sig ws (a : as) (WfSTysCons wa was) c r rho =
    mkPayloadRelCons
        sig
        ws
        a
        (substSTySize c r a)
        wa
        (wfSubstSTySize c r wa)
        (insertNat c (evalSize rho r) rho)
        rho
        (\rx -> red0SubstFwd sig ws a wa c r rho rx)
        (red0SubstFwdPayload sig ws as was c r rho)

-- | Build backward-substitution 'PayloadRel'.
red0SubstBwdPayload ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (as :: List STy) ->
    WfSTys sig Zero as ->
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) ->
    PayloadRel sig (substSTysSize c r as) as rho (insertNat c (evalSize rho r) rho)
red0SubstBwdPayload _ _ [] WfSTysNil _ _ _ = PRNil
red0SubstBwdPayload sig ws (a : as) (WfSTysCons wa was) c r rho =
    mkPayloadRelCons
        sig
        ws
        (substSTySize c r a)
        a
        (wfSubstSTySize c r wa)
        wa
        rho
        (insertNat c (evalSize rho r) rho)
        (\rx -> red0SubstBwd sig ws a wa c r rho rx)
        (red0SubstBwdPayload sig ws as was c r rho)

-- | Forward size-substitution invariance of 'Red1' (structurally decreasing on 'Red1').
red1SubstFwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL1 t ->
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) ->
    Red1 sig (insertNat c (evalSize rho r) rho) t e ->
    Red1 sig rho (substSTySize c r t) e
red1SubstFwd sig ws t _ c r rho (R1Base wf0 r0) =
    R1Base (wfSubstSTySize c r wf0) (red0SubstFwd sig ws t wf0 c r rho r0)
red1SubstFwd sig ws (STArr a b) wft c r rho (R1Arr wfa norm fn) =
    case wfExtractArr wft of
        (_, wfb) ->
            R1Arr
                (wfSubstSTySize c r wfa)
                norm
                (\x rx -> red1SubstFwd sig ws b wfb c r rho (fn x (red0SubstBwd sig ws a wfa c r rho rx)))
red1SubstFwd sig ws (STAllSize b) wft c r rho (R1AllSize norm fn) =
    let wfb = wfExtractAllSize wft
     in R1AllSize
            norm
            ( \m -> case evalSizeShift Zero m rho r of
                Refl -> red1SubstFwd sig ws b wfb (Succ c) (shiftSize Zero r) (m : rho) (fn m)
            )
red1SubstFwd sig ws (STLtArr i s b) wft c r rho (R1LtArr norm fn) =
    let wfb = wfExtractLtArr wft
     in case evalSizeSubstAt c r rho i of
            Refl -> case evalExtSizeSubstAt c r rho s of
                Refl -> R1LtArr norm (\lt -> red1SubstFwd sig ws b wfb c r rho (fn lt))
red1SubstFwd sig ws (STLeArr s1 s2 b) wft c r rho (R1LeArr norm fn) =
    let wfb = wfExtractLeArr wft
     in case evalExtSizeSubstAt c r rho s1 of
            Refl -> case evalExtSizeSubstAt c r rho s2 of
                Refl -> R1LeArr norm (\le -> red1SubstFwd sig ws b wfb c r rho (fn le))
red1SubstFwd sig ws (STAllType b) wft c r rho (R1AllType norm fn) =
    let wfb = wfExtractAllType wft
     in R1AllType
            norm
            ( \u wfu ->
                let u' = shiftSTySize c u
                    wfu' = wfShiftSTySize c wfu
                 in case substSizeSubstTypeSTy c r Zero u' b of
                        Refl -> case substShiftSTySize c r u of
                            Refl ->
                                red1SubstFwd
                                    sig
                                    ws
                                    (substSTyType Zero u' b)
                                    (wfSubstSTyType Zero Zero u' b LEZero wfu' wfb)
                                    c
                                    r
                                    rho
                                    (fn u' wfu')
            )

-- | Invert 'wfSubstSTySize' at 'SL0' (size substitution preserves type structure and level).
wfSubstSTySizeInv ::
    foreach (t :: STy) (c :: Nat) (r :: SizeExpr) ->
    WfSTy sig tvCount SL0 (substSTySize c r t) ->
    WfSTy sig tvCount SL0 t
wfSubstSTySizeInv (STVar _) _ _ (WfSTVar lt) = WfSTVar lt
wfSubstSTySizeInv STUnit _ _ WfSTUnit = WfSTUnit
wfSubstSTySizeInv STBool _ _ WfSTBool = WfSTBool
wfSubstSTySizeInv STNat _ _ WfSTNat = WfSTNat
wfSubstSTySizeInv (STProd a b) c r (WfSTProd wa wb) =
    WfSTProd (wfSubstSTySizeInv a c r wa) (wfSubstSTySizeInv b c r wb)
wfSubstSTySizeInv (STArr a b) c r (WfSTArr wa wb) =
    WfSTArr (wfSubstSTySizeInv a c r wa) (wfSubstSTySizeInv b c r wb)
wfSubstSTySizeInv (STAllSize b) c r (WfSTAllSize wb) =
    WfSTAllSize (wfSubstSTySizeInv b (Succ c) (shiftSize Zero r) wb)
wfSubstSTySizeInv (STLtArr _ _ b) c r (WfSTLtArr wb) =
    WfSTLtArr (wfSubstSTySizeInv b c r wb)
wfSubstSTySizeInv (STLeArr _ _ b) c r (WfSTLeArr wb) =
    WfSTLeArr (wfSubstSTySizeInv b c r wb)
wfSubstSTySizeInv (STDelayed _ b) c r (WfSTDelayed wb) =
    WfSTDelayed (wfSubstSTySizeInv b (Succ c) (shiftSize Zero r) wb)
wfSubstSTySizeInv (STList _ a) c r (WfSTList wa) =
    WfSTList (wfSubstSTySizeInv a c r wa)
wfSubstSTySizeInv (STMu _ _ as) c r (WfSTMu ld eqLen was) =
    WfSTMu ld (case lenSubstSTysSizeRaw c r as of Refl -> eqLen) (wfSubstSTysSizeInv as c r was)
wfSubstSTySizeInv (STNu _ _ as) c r (WfSTNu ld eqLen was) =
    WfSTNu ld (case lenSubstSTysSizeRaw c r as of Refl -> eqLen) (wfSubstSTysSizeInv as c r was)
wfSubstSTySizeInv (STAllType _) _ _ wfSub = case wfSub of {}

-- | Pointwise 'wfSubstSTySizeInv'.
wfSubstSTysSizeInv ::
    foreach (ts :: List STy) (c :: Nat) (r :: SizeExpr) ->
    WfSTys sig tvCount (substSTysSize c r ts) ->
    WfSTys sig tvCount ts
wfSubstSTysSizeInv [] _ _ WfSTysNil = WfSTysNil
wfSubstSTysSizeInv (t : ts) c r (WfSTysCons wt wts) =
    WfSTysCons (wfSubstSTySizeInv t c r wt) (wfSubstSTysSizeInv ts c r wts)

-- | Backward size-substitution invariance of 'Red1' (structurally decreasing on 'Red1').
red1SubstBwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL1 t ->
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) ->
    Red1 sig rho (substSTySize c r t) e ->
    Red1 sig (insertNat c (evalSize rho r) rho) t e
red1SubstBwd sig ws t wft c r rho r1 = case t of
    STVar _ -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STUnit -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STBool -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STNat -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STProd _ _ -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STDelayed _ _ -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STList _ _ -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STMu _ _ _ -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STNu _ _ _ -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
    STArr a b -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
        R1Arr _ norm fn -> case wfExtractArr wft of
            (wfa, wfb) ->
                R1Arr wfa norm (\x rx -> red1SubstBwd sig ws b wfb c r rho (fn x (red0SubstFwd sig ws a wfa c r rho rx)))
    STAllSize b -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
        R1AllSize norm fn ->
            let wfb = wfExtractAllSize wft
             in R1AllSize
                    norm
                    ( \m -> case evalSizeShift Zero m rho r of
                        Refl -> red1SubstBwd sig ws b wfb (Succ c) (shiftSize Zero r) (m : rho) (fn m)
                    )
    STLtArr i s b -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
        R1LtArr norm fn ->
            let wfb = wfExtractLtArr wft
             in case evalSizeSubstAt c r rho i of
                    Refl -> case evalExtSizeSubstAt c r rho s of
                        Refl -> R1LtArr norm (\lt -> red1SubstBwd sig ws b wfb c r rho (fn lt))
    STLeArr s1 s2 b -> case r1 of
        R1Base wfSub r0 -> doBase wfSub r0
        R1LeArr norm fn ->
            let wfb = wfExtractLeArr wft
             in case evalExtSizeSubstAt c r rho s1 of
                    Refl -> case evalExtSizeSubstAt c r rho s2 of
                        Refl -> R1LeArr norm (\le -> red1SubstBwd sig ws b wfb c r rho (fn le))
    STAllType b -> case r1 of
        R1Base wfSub _ -> case wfSub of {}
        R1AllType norm fn ->
            let wfb = wfExtractAllType wft
             in R1AllType
                    norm
                    ( \u' wfu' ->
                        let u = substSTySize c r u'
                            wfu = wfSubstSTySize c r wfu'
                         in case substSizeSubstTypeSTy c r Zero u' b of
                                Refl ->
                                    red1SubstBwd
                                        sig
                                        ws
                                        (substSTyType Zero u' b)
                                        (wfSubstSTyType Zero Zero u' b LEZero wfu' wfb)
                                        c
                                        r
                                        rho
                                        (fn u wfu)
                    )
  where
    doBase ::
        WfSTy sig Zero SL0 (substSTySize c r t) ->
        Red0 sig (substSTySize c r t) rho e ->
        Red1 sig (insertNat c (evalSize rho r) rho) t e
    doBase wfSub r0 =
        let wf0 = wfSubstSTySizeInv t c r wfSub
         in R1Base wf0 (red0SubstBwd sig ws t wf0 c r rho r0)

-- | Forward size-shift invariance of 'Red1' (derived from 'red1SubstBwd' via 'natToSize').
red1ShiftFwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL1 t ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    Red1 sig rho t e ->
    Red1 sig (insertNat c v rho) (shiftSTySize c t) e
red1ShiftFwd sig ws t wft c v rho r1 =
    case evalSizeNat rho v of
        Refl -> case substShiftSTySize c (natToSize v) t of
            Refl -> red1SubstBwd sig ws (shiftSTySize c t) (wfShiftSTySize c wft) c (natToSize v) rho r1

-- | Backward size-shift invariance of 'Red1' (derived from 'red1SubstFwd' via 'natToSize').
red1ShiftBwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (t :: STy) ->
    WfSTy sig Zero SL1 t ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    Red1 sig (insertNat c v rho) (shiftSTySize c t) e ->
    Red1 sig rho t e
red1ShiftBwd sig ws t wft c v rho r1 =
    case evalSizeNat rho v of
        Refl -> case substShiftSTySize c (natToSize v) t of
            Refl -> red1SubstFwd sig ws (shiftSTySize c t) (wfShiftSTySize c wft) c (natToSize v) rho r1

-- | Unified backward size-shift invariance at 'SLevel'.
redAtShiftBwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (lvl :: SLevel) (t :: STy) ->
    WfSTy sig Zero lvl t ->
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    RedAt sig lvl (insertNat c v rho) (shiftSTySize c t) e ->
    RedAt sig lvl rho t e
redAtShiftBwd sig ws SL0 t wft c v rho r = red0ShiftBwd sig ws t wft c v rho r
redAtShiftBwd sig ws SL1 t wft c v rho r = red1ShiftBwd sig ws t wft c v rho r

-- | Unified forward size-substitution invariance at 'SLevel'.
redAtSubstFwd ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (lvl :: SLevel) (t :: STy) ->
    WfSTy sig Zero lvl t ->
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) ->
    RedAt sig lvl (insertNat c (evalSize rho r) rho) t e ->
    RedAt sig lvl rho (substSTySize c r t) e
redAtSubstFwd sig ws SL0 t wft c r rho x = red0SubstFwd sig ws t wft c r rho x
redAtSubstFwd sig ws SL1 t wft c r rho x = red1SubstFwd sig ws t wft c r rho x

--------------------------------------------------------------------------------
-- Layer B: Contravariant antitonicity and Abel LMCS 2008 EInfty co-continuity
--------------------------------------------------------------------------------

-- | Split @isContravariant (joinPol p1 p2) :~: True@.
isContraJoin ::
    foreach (p1 :: Polarity) (p2 :: Polarity) ->
    isContravariant (joinPol p1 p2) :~: True ->
    Tuple2 (isContravariant p1 :~: True) (isContravariant p2 :~: True)
isContraJoin Irr Irr Refl = (Refl, Refl)
isContraJoin Irr Neg Refl = (Refl, Refl)
isContraJoin Irr Pos eq = case eq of {}
isContraJoin Irr Inv eq = case eq of {}
isContraJoin Neg Irr Refl = (Refl, Refl)
isContraJoin Neg Neg Refl = (Refl, Refl)
isContraJoin Neg Pos eq = case eq of {}
isContraJoin Neg Inv eq = case eq of {}
isContraJoin Pos Irr eq = case eq of {}
isContraJoin Pos Neg eq = case eq of {}
isContraJoin Pos Pos eq = case eq of {}
isContraJoin Pos Inv eq = case eq of {}
isContraJoin Inv Irr eq = case eq of {}
isContraJoin Inv Neg eq = case eq of {}
isContraJoin Inv Pos eq = case eq of {}
isContraJoin Inv Inv eq = case eq of {}

-- | Split @isCovariant (joinPol p1 p2) :~: True@.
isCovJoin ::
    foreach (p1 :: Polarity) (p2 :: Polarity) ->
    isCovariant (joinPol p1 p2) :~: True ->
    Tuple2 (isCovariant p1 :~: True) (isCovariant p2 :~: True)
isCovJoin Irr Irr Refl = (Refl, Refl)
isCovJoin Irr Pos Refl = (Refl, Refl)
isCovJoin Irr Neg eq = case eq of {}
isCovJoin Irr Inv eq = case eq of {}
isCovJoin Pos Irr Refl = (Refl, Refl)
isCovJoin Pos Pos Refl = (Refl, Refl)
isCovJoin Pos Neg eq = case eq of {}
isCovJoin Pos Inv eq = case eq of {}
isCovJoin Neg Irr eq = case eq of {}
isCovJoin Neg Pos eq = case eq of {}
isCovJoin Neg Neg eq = case eq of {}
isCovJoin Neg Inv eq = case eq of {}
isCovJoin Inv Irr eq = case eq of {}
isCovJoin Inv Pos eq = case eq of {}
isCovJoin Inv Neg eq = case eq of {}
isCovJoin Inv Inv eq = case eq of {}

-- | A depth-0 'PosSTy' has 'Irr' polarity for every size variable.
posZeroPolIrr :: foreach (v :: Nat) -> PosSTy sig bound Zero arity f -> sizePolOf v f :~: Irr
posZeroPolIrr _ (PSTVar _) = Refl
posZeroPolIrr _ PSTUnit = Refl
posZeroPolIrr _ PSTBool = Refl
posZeroPolIrr _ PSTNat = Refl
posZeroPolIrr v (PSTProd a b) = case posZeroPolIrr v a of
    Refl -> case posZeroPolIrr v b of Refl -> Refl
posZeroPolIrr v (PSTArr a b) = case posZeroPolIrr v a of
    Refl -> case posZeroPolIrr v b of Refl -> Refl
posZeroPolIrr v (PSTList fs a) = case fs of
    FSZero -> posZeroPolIrr v a
    FSInfty -> posZeroPolIrr v a
    FSVar lt -> case notLtZero lt of {}
posZeroPolIrr v (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> posZeroPolIrrList v xs
    FSInfty -> posZeroPolIrrList v xs
    FSVar lt -> case notLtZero lt of {}
posZeroPolIrr v (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> posZeroPolIrrList v xs
    FSInfty -> posZeroPolIrrList v xs
    FSVar lt -> case notLtZero lt of {}

-- | Pointwise 'posZeroPolIrr'.
posZeroPolIrrList :: foreach (v :: Nat) -> PosSTys sig bound Zero arity fs -> sizePolOfList v fs :~: Irr
posZeroPolIrrList _ PSTsNil = Refl
posZeroPolIrrList v (PSTsCons f fs) = case posZeroPolIrr v f of
    Refl -> case posZeroPolIrrList v fs of Refl -> Refl

-- | Arithmetic helpers for diagonal co-continuity bounds.
lePlusL :: foreach (a :: Nat) (b :: Nat) -> LE a (plusN a b)
lePlusL Zero _ = LEZero
lePlusL (Succ a) b = LESucc (lePlusL a b)

lePlusR :: foreach (a :: Nat) (b :: Nat) -> LE b (plusN a b)
lePlusR Zero b = leRefl b
lePlusR (Succ a) b = leSuccR (lePlusR a b)

-- | Contravariant antitonicity of 'PosSTy sig d (Succ Zero) arity' under @n2 <= n1@.
posContraAnti ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (f :: STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    isContravariant (sizePolOf Zero f) :~: True ->
    foreach (n1 :: Nat) (n2 :: Nat) (rho :: SizeEnv) ->
    LE n2 n1 ->
    Red0 sig (SubstPayloadUnder1 args f) (n1 : rho) e ->
    Red0 sig (SubstPayloadUnder1 args f) (n2 : rho) e
posContraAnti sig ws _ _ _ args eqLen was (STVar x) (PSTVar lt) _ n1 n2 rho _ r =
    case nthShiftSTysSize Zero args lt eqLen of
        Refl ->
            let wa = wfNthSTy lt eqLen was
                r0 = red0ShiftBwd sig ws (nthSTy args x) wa Zero n1 rho r
             in red0ShiftFwd sig ws (nthSTy args x) wa Zero n2 rho r0
posContraAnti _ _ _ _ _ _ _ _ STUnit PSTUnit _ _ _ _ _ r = redUnitCast r
posContraAnti _ _ _ _ _ _ _ _ STBool PSTBool _ _ _ _ _ r = redBoolCast r
posContraAnti _ _ _ _ _ _ _ _ STNat PSTNat _ _ _ _ _ r = redNatCast r
posContraAnti sig ws bound d leD args eqLen was (STProd a b) (PSTProd pa pb) eqC n1 n2 rho leN r =
    case isContraJoin (sizePolOf Zero a) (sizePolOf Zero b) eqC of
        (eqA, eqB) ->
            mapRedProd
                (\rx -> posContraAnti sig ws bound d leD args eqLen was a pa eqA n1 n2 rho leN rx)
                (\rx -> posContraAnti sig ws bound d leD args eqLen was b pb eqB n1 n2 rho leN rx)
                r
posContraAnti sig ws bound d leD args eqLen was (STArr a b) (PSTArr pa pb) eqC n1 n2 rho leN r =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
        Refl -> case posZeroPolIrr Zero pa of
            Refl -> case r of
                MkRedArr norm fn ->
                    MkRedArr
                        norm
                        ( \x rx ->
                            posContraAnti
                                sig
                                ws
                                bound
                                d
                                leD
                                args
                                eqLen
                                was
                                b
                                pb
                                eqC
                                n1
                                n2
                                rho
                                leN
                                (fn x (posZeroEnvIndep sig ws bound d leD a pa (n2 : rho) (n1 : rho) rx))
                        )
posContraAnti sig ws bound d leD args eqLen was (STList s a) (PSTList fs pa) eqC n1 n2 rho leN r =
    case fs of
        FSZero -> case r of
            MkSListVal sl ->
                MkSListVal
                    ( mapSListOrd
                        (FinNat Zero)
                        (NatInfLEFin LEZero)
                        (\rx -> posContraAnti sig ws bound d leD args eqLen was a pa eqC n1 n2 rho leN rx)
                        sl
                    )
        FSInfty -> case r of
            MkSListVal sl ->
                MkSListVal
                    ( mapSListOrd
                        Infty
                        NatInfLEInfty
                        (\rx -> posContraAnti sig ws bound d leD args eqLen was a pa eqC n1 n2 rho leN rx)
                        sl
                    )
        FSVar (LESucc LEZero) -> case isContraJoin Pos (sizePolOf Zero a) eqC of
            (bad, _) -> case bad of {}
posContraAnti sig ws bound d leD args eqLen was (STMu d' s xs) (PSTMu lt ld fs eqL pxs) eqC n1 n2 rho leN r =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case fs of
            FSZero -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                        Refl -> case r of
                            MkMuVal mv ->
                                MkMuVal
                                    ( mapMuValOrd
                                        (FinNat Zero)
                                        ( muDeclEnvMap
                                            sig
                                            ws
                                            bound'
                                            d'
                                            (ltSuccToLe (ltLeTrans lt leD))
                                            (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                            (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                            eqL
                                            (n1 : rho)
                                            (n2 : rho)
                                            (posContraAntiList sig ws bound d leD args eqLen was xs pxs eqC n1 n2 rho leN)
                                            (lookupDeclCons sig d')
                                            wfCons
                                        )
                                        (NatInfLEFin LEZero)
                                        mv
                                    )
            FSInfty -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                        Refl -> case r of
                            MkMuVal mv ->
                                MkMuVal
                                    ( mapMuValOrd
                                        Infty
                                        ( muDeclEnvMap
                                            sig
                                            ws
                                            bound'
                                            d'
                                            (ltSuccToLe (ltLeTrans lt leD))
                                            (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                            (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                            eqL
                                            (n1 : rho)
                                            (n2 : rho)
                                            (posContraAntiList sig ws bound d leD args eqLen was xs pxs eqC n1 n2 rho leN)
                                            (lookupDeclCons sig d')
                                            wfCons
                                        )
                                        NatInfLEInfty
                                        mv
                                    )
            FSVar (LESucc LEZero) -> case isContraJoin Pos (sizePolOfList Zero xs) eqC of
                (bad, _) -> case bad of {}
posContraAnti sig ws bound d leD args eqLen was (STNu d' s xs) (PSTNu lt ld fs eqL pxs) eqC n1 n2 rho leN r =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case fs of
            FSZero -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero args of
                            Refl -> case r of
                                MkNuVal nv ->
                                    MkNuVal
                                        ( mapNuValOrd
                                            (FinNat Zero)
                                            (FinNat Zero)
                                            (NatInfLEFin LEZero)
                                            ( nuDeclAnti
                                                sig
                                                ws
                                                bound'
                                                d'
                                                (ltSuccToLe (ltLeTrans lt leD))
                                                (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                eqL
                                                (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                (n1 : rho)
                                                (n2 : rho)
                                                (posContraAntiList sig ws bound d leD args eqLen was xs pxs eqC n1 n2 rho leN)
                                                (lookupDeclCons sig d')
                                                wfCons
                                            )
                                            nv
                                        )
            FSInfty -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero args of
                            Refl -> case r of
                                MkNuVal nv ->
                                    MkNuVal
                                        ( mapNuValOrd
                                            Infty
                                            Infty
                                            NatInfLEInfty
                                            ( nuDeclAnti
                                                sig
                                                ws
                                                bound'
                                                d'
                                                (ltSuccToLe (ltLeTrans lt leD))
                                                (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                eqL
                                                (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                (n1 : rho)
                                                (n2 : rho)
                                                (posContraAntiList sig ws bound d leD args eqLen was xs pxs eqC n1 n2 rho leN)
                                                (lookupDeclCons sig d')
                                                wfCons
                                            )
                                            nv
                                        )
            FSVar (LESucc LEZero) -> case isContraJoin Neg (sizePolOfList Zero xs) eqC of
                (_, eqXs) -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                            Refl -> case lenShiftSTysSizeRaw Zero args of
                                Refl -> case r of
                                    MkNuVal nv ->
                                        MkNuVal
                                            ( mapNuValOrd
                                                (FinNat n1)
                                                (FinNat n2)
                                                (NatInfLEFin leN)
                                                ( nuDeclAnti
                                                    sig
                                                    ws
                                                    bound'
                                                    d'
                                                    (ltSuccToLe (ltLeTrans lt leD))
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                    eqL
                                                    (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                    (n1 : rho)
                                                    (n2 : rho)
                                                    (posContraAntiList sig ws bound d leD args eqLen was xs pxs eqXs n1 n2 rho leN)
                                                    (lookupDeclCons sig d')
                                                    wfCons
                                                )
                                                nv
                                            )

-- | @nthSTy (shiftSTysSize c args) x :~: shiftSTySize c (nthSTy args x)@.
nthShiftSTysSize ::
    foreach (c :: Nat) (args :: List STy) ->
    LTNat x arity ->
    lenSTys args :~: arity ->
    nthSTy (shiftSTysSize c args) x :~: shiftSTySize c (nthSTy args x)
nthShiftSTysSize _ (_ : _) (LESucc LEZero) Refl = Refl
nthShiftSTysSize c (_ : args) (LESucc (LESucc lt)) Refl = nthShiftSTysSize c args (LESucc lt) Refl

-- | Pointwise 'posContraAnti' building a 'PayloadRel'.
posContraAntiList ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (xs :: List STy) ->
    PosSTys sig d (Succ Zero) arity xs ->
    isContravariant (sizePolOfList Zero xs) :~: True ->
    foreach (n1 :: Nat) (n2 :: Nat) (rho :: SizeEnv) ->
    LE n2 n1 ->
    PayloadRel
        sig
        (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
        (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
        (n1 : rho)
        (n2 : rho)
posContraAntiList _ _ _ _ _ _ _ _ [] PSTsNil _ _ _ _ _ = PRNil
posContraAntiList sig ws bound d leD args eqLen was (x : xs) (PSTsCons px pxs) eqC n1 n2 rho leN =
    case isContraJoin (sizePolOf Zero x) (sizePolOfList Zero xs) eqC of
        (eqX, eqXs) ->
            let wx = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) (case lenShiftSTysSizeRaw Zero args of Refl -> eqLen) (wfShiftSTysSize Zero was) px
             in mkPayloadRelCons
                    sig
                    ws
                    (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) x)
                    (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) x)
                    wx
                    wx
                    (n1 : rho)
                    (n2 : rho)
                    (\rx -> posContraAnti sig ws bound d leD args eqLen was x px eqX n1 n2 rho leN rx)
                    (posContraAntiList sig ws bound d leD args eqLen was xs pxs eqXs n1 n2 rho leN)

-- | Build full antitonic 'NuBinRel' for all constructors of a coinductive declaration @d@ at root 'BPHere'.
nuDeclAnti ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as2 ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    NuBinRel (Red0Bin sig (nuConsTree as1 cons)) (Red0Bin sig (nuConsTree as2 cons)) (NKDecl (nuConsCodes cons)) BPHere rho1 rho2
nuDeclAnti sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr cons wfCons =
    nuDeclAntiAt sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr cons wfCons Refl Refl

-- | Path-parameterized builder for 'nuDeclAnti'.
nuDeclAntiAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as2 ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    BinSub root1 p :~: Red0Bin sig (nuConsTree as1 cons) ->
    BinSub root2 p :~: Red0Bin sig (nuConsTree as2 cons) ->
    NuBinRel root1 root2 (NKDecl (nuConsCodes cons)) p rho1 rho2
nuDeclAntiAt _ _ _ _ _ _ _ _ _ _ _ _ [] WfSConsNil _ _ = NBRDeclNil
nuDeclAntiAt _ _ _ _ _ _ _ _ _ _ _ _ (MkSCon True _ : _) (WfSConsCons wfc _) _ _ = case wfc of {}
nuDeclAntiAt sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr (MkSCon False fs : cons) (WfSConsCons (WfSNuCon nfs) rest) Refl Refl =
    NBRDeclCons
        (nuFieldsAntiAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr fs nfs Refl Refl)
        (nuDeclAntiAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr cons rest Refl Refl)

-- | Build full antitonic 'NuBinRel' for one coinductive constructor's fields at path @p@.
nuFieldsAntiAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as2 ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (fs :: List STy) ->
    NuFieldsOk sig d arity fs ->
    BinSub root1 p :~: Red0Bin sig (nuFieldsTree as1 fs) ->
    BinSub root2 p :~: Red0Bin sig (nuFieldsTree as2 fs) ->
    NuBinRel root1 root2 (NKFields (nuFieldsCodes fs)) p rho1 rho2
nuFieldsAntiAt _ _ _ _ _ _ _ _ _ _ _ _ [] NFsNil _ _ = NBRFieldsNil
nuFieldsAntiAt sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr (f : fs) (NFsCons nf nfs) Refl Refl =
    NBRFieldsCons
        (nuFieldAntiAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr f nf Refl Refl)
        (nuFieldsAntiAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr fs nfs Refl Refl)

-- | Build full antitonic 'NuBinRel' for one coinductive field at path @p@.
nuFieldAntiAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as2 ->
    foreach (rho1 :: SizeEnv) (rho2 :: SizeEnv) ->
    PayloadRel sig as1 as2 rho1 rho2 ->
    foreach (f :: STy) ->
    NuFieldOk sig d arity f ->
    BinSub root1 p :~: Red0Bin sig (nuFieldTree as1 f) ->
    BinSub root2 p :~: Red0Bin sig (nuFieldTree as2 f) ->
    NuBinRel root1 root2 (NKField (nuFieldCode f)) p rho1 rho2
nuFieldAntiAt sig ws bound d leD as1 as2 eqLen was2 rho1 rho2 pr f (NFBase eqC pf) eq1 eq2 =
    case posNoDelayed @as1 pf of
        Refl -> case posNoDelayed @as2 pf of
            Refl -> case posNoDelayedCode pf of
                Refl -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case payloadRelLen pr of
                            Refl ->
                                NBRBase
                                    ( \n1 n2 leN r ->
                                        posContraAnti
                                            sig
                                            ws
                                            bound
                                            d
                                            leD
                                            as2
                                            eqLen
                                            was2
                                            f
                                            pf
                                            eqC
                                            n1
                                            n2
                                            rho2
                                            leN
                                            (posEnvMap1 sig ws bound d leD as1 as2 eqLen rho1 rho2 pr [] n1 f pf r)
                                    )
nuFieldAntiAt _ _ _ _ _ _ _ _ _ _ _ _ _ NFDelaySelf _ _ = NBRDelaySelf
nuFieldAntiAt sig ws bound d leD _ _ _ _ rho1 rho2 _ (STDelayed _ (STArr a _)) (NFDelayArr pa) Refl Refl =
    NBRDelayArr (posZeroEnvIndep sig ws bound d leD a pa rho2 rho1)

-- | A 'PayloadRel' equates the lengths of its two payload lists.
payloadRelLen :: PayloadRel sig as1 as2 rho1 rho2 -> lenSTys as1 :~: lenSTys as2
payloadRelLen PRNil = Refl
payloadRelLen (PRCons _ rest) = case payloadRelLen rest of Refl -> Refl

-- | Contravariant narrowing from @EInfty@ down to any finite size @n@ (for 'STyConNu' at @EInfty@).
posContraFromInfty ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (f :: STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    isContravariant (sizePolOf Zero f) :~: True ->
    foreach (n :: Nat) (rho :: SizeEnv) ->
    Red0 sig (instSTyParams Zero args EInfty f) rho e ->
    Red0 sig (SubstPayloadUnder1 args f) (n : rho) e
posContraFromInfty sig ws _ _ _ args eqLen was (STVar x) (PSTVar lt) _ n rho r =
    case nthShiftSTysSize Zero args lt eqLen of
        Refl -> red0ShiftFwd sig ws (nthSTy args x) (wfNthSTy lt eqLen was) Zero n rho r
posContraFromInfty _ _ _ _ _ _ _ _ STUnit PSTUnit _ _ _ r = redUnitCast r
posContraFromInfty _ _ _ _ _ _ _ _ STBool PSTBool _ _ _ r = redBoolCast r
posContraFromInfty _ _ _ _ _ _ _ _ STNat PSTNat _ _ _ r = redNatCast r
posContraFromInfty sig ws bound d leD args eqLen was (STProd a b) (PSTProd pa pb) eqC n rho r =
    case isContraJoin (sizePolOf Zero a) (sizePolOf Zero b) eqC of
        (eqA, eqB) ->
            mapRedProd
                (\rx -> posContraFromInfty sig ws bound d leD args eqLen was a pa eqA n rho rx)
                (\rx -> posContraFromInfty sig ws bound d leD args eqLen was b pb eqB n rho rx)
                r
posContraFromInfty sig ws bound d leD args eqLen was (STArr a b) (PSTArr pa pb) eqC n rho r =
    case posZeroNoArgs Zero args EInfty pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
            Refl -> case posZeroPolIrr Zero pa of
                Refl -> case r of
                    MkRedArr norm fn ->
                        MkRedArr
                            norm
                            ( \x rx ->
                                posContraFromInfty
                                    sig
                                    ws
                                    bound
                                    d
                                    leD
                                    args
                                    eqLen
                                    was
                                    b
                                    pb
                                    eqC
                                    n
                                    rho
                                    (fn x (posZeroEnvIndep sig ws bound d leD a pa (n : rho) rho rx))
                            )
posContraFromInfty sig ws bound d leD args eqLen was (STList s a) (PSTList fs pa) eqC n rho r =
    case fs of
        FSZero -> case r of
            MkSListVal sl ->
                MkSListVal
                    ( mapSListOrd
                        (FinNat Zero)
                        (NatInfLEFin LEZero)
                        (\rx -> posContraFromInfty sig ws bound d leD args eqLen was a pa eqC n rho rx)
                        sl
                    )
        FSInfty -> case r of
            MkSListVal sl ->
                MkSListVal
                    ( mapSListOrd
                        Infty
                        NatInfLEInfty
                        (\rx -> posContraFromInfty sig ws bound d leD args eqLen was a pa eqC n rho rx)
                        sl
                    )
        FSVar (LESucc LEZero) -> case isContraJoin Pos (sizePolOf Zero a) eqC of
            (bad, _) -> case bad of {}
posContraFromInfty sig ws bound d leD args eqLen was (STMu d' s xs) (PSTMu lt ld fs eqL pxs) eqC n rho r =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case fs of
            FSZero -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        MkMuVal mv ->
                            case lenInstSTysParamsZero Zero args EInfty pxs of
                                Refl ->
                                    MkMuVal
                                        ( mapMuValOrd
                                            (FinNat Zero)
                                            ( muDeclEnvMap
                                                sig
                                                ws
                                                bound'
                                                d'
                                                (ltSuccToLe (ltLeTrans lt leD))
                                                (instSTysParams Zero args EInfty xs)
                                                (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                eqL
                                                rho
                                                (n : rho)
                                                (posContraFromInftyList sig ws bound d leD args eqLen was xs pxs eqC n rho)
                                                (lookupDeclCons sig d')
                                                wfCons
                                            )
                                            (NatInfLEFin LEZero)
                                            mv
                                        )
            FSInfty -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        MkMuVal mv ->
                            case lenInstSTysParamsZero Zero args EInfty pxs of
                                Refl ->
                                    MkMuVal
                                        ( mapMuValOrd
                                            Infty
                                            ( muDeclEnvMap
                                                sig
                                                ws
                                                bound'
                                                d'
                                                (ltSuccToLe (ltLeTrans lt leD))
                                                (instSTysParams Zero args EInfty xs)
                                                (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                eqL
                                                rho
                                                (n : rho)
                                                (posContraFromInftyList sig ws bound d leD args eqLen was xs pxs eqC n rho)
                                                (lookupDeclCons sig d')
                                                wfCons
                                            )
                                            NatInfLEInfty
                                            mv
                                        )
            FSVar (LESucc LEZero) -> case isContraJoin Pos (sizePolOfList Zero xs) eqC of
                (bad, _) -> case bad of {}
posContraFromInfty sig ws bound d leD args eqLen was (STNu d' s xs) (PSTNu lt ld fs eqL pxs) eqC n rho r =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case fs of
            FSZero -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        MkNuVal nv ->
                            case lenInstSTysParamsZero Zero args EInfty pxs of
                                Refl -> case lenShiftSTysSizeRaw Zero args of
                                    Refl ->
                                        MkNuVal
                                            ( mapNuValOrd
                                                (FinNat Zero)
                                                (FinNat Zero)
                                                (NatInfLEFin LEZero)
                                                ( nuDeclAnti
                                                    sig
                                                    ws
                                                    bound'
                                                    d'
                                                    (ltSuccToLe (ltLeTrans lt leD))
                                                    (instSTysParams Zero args EInfty xs)
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                    eqL
                                                    (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                    rho
                                                    (n : rho)
                                                    (posContraFromInftyList sig ws bound d leD args eqLen was xs pxs eqC n rho)
                                                    (lookupDeclCons sig d')
                                                    wfCons
                                                )
                                                nv
                                            )
            FSInfty -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        MkNuVal nv ->
                            case lenInstSTysParamsZero Zero args EInfty pxs of
                                Refl -> case lenShiftSTysSizeRaw Zero args of
                                    Refl ->
                                        MkNuVal
                                            ( mapNuValOrd
                                                Infty
                                                Infty
                                                NatInfLEInfty
                                                ( nuDeclAnti
                                                    sig
                                                    ws
                                                    bound'
                                                    d'
                                                    (ltSuccToLe (ltLeTrans lt leD))
                                                    (instSTysParams Zero args EInfty xs)
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                    eqL
                                                    (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                    rho
                                                    (n : rho)
                                                    (posContraFromInftyList sig ws bound d leD args eqLen was xs pxs eqC n rho)
                                                    (lookupDeclCons sig d')
                                                    wfCons
                                                )
                                                nv
                                            )
            FSVar (LESucc LEZero) -> case isContraJoin Neg (sizePolOfList Zero xs) eqC of
                (_, eqXs) -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case r of
                            MkNuVal nv ->
                                case lenInstSTysParamsZero Zero args EInfty pxs of
                                    Refl -> case lenShiftSTysSizeRaw Zero args of
                                        Refl ->
                                            MkNuVal
                                                ( mapNuValOrd
                                                    Infty
                                                    (FinNat n)
                                                    NatInfLEInfty
                                                    ( nuDeclAnti
                                                        sig
                                                        ws
                                                        bound'
                                                        d'
                                                        (ltSuccToLe (ltLeTrans lt leD))
                                                        (instSTysParams Zero args EInfty xs)
                                                        (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                        eqL
                                                        (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                        rho
                                                        (n : rho)
                                                        (posContraFromInftyList sig ws bound d leD args eqLen was xs pxs eqXs n rho)
                                                        (lookupDeclCons sig d')
                                                        wfCons
                                                    )
                                                    nv
                                                )

-- | Pointwise 'posContraFromInfty' building a 'PayloadRel'.
posContraFromInftyList ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (xs :: List STy) ->
    PosSTys sig d (Succ Zero) arity xs ->
    isContravariant (sizePolOfList Zero xs) :~: True ->
    foreach (n :: Nat) (rho :: SizeEnv) ->
    PayloadRel
        sig
        (instSTysParams Zero args EInfty xs)
        (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
        rho
        (n : rho)
posContraFromInftyList _ _ _ _ _ _ _ _ [] PSTsNil _ _ _ = PRNil
posContraFromInftyList sig ws bound d leD args eqLen was (x : xs) (PSTsCons px pxs) eqC n rho =
    case isContraJoin (sizePolOf Zero x) (sizePolOfList Zero xs) eqC of
        (eqX, eqXs) ->
            let wx1 = wfInstPosSTy Zero args EInfty eqLen was px
                wx2 = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) (case lenShiftSTysSizeRaw Zero args of Refl -> eqLen) (wfShiftSTysSize Zero was) px
             in mkPayloadRelCons
                    sig
                    ws
                    (instSTyParams Zero args EInfty x)
                    (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) x)
                    wx1
                    wx2
                    rho
                    (n : rho)
                    (\rx -> posContraFromInfty sig ws bound d leD args eqLen was x px eqX n rho rx)
                    (posContraFromInftyList sig ws bound d leD args eqLen was xs pxs eqXs n rho)

--------------------------------------------------------------------------------
-- Layer B (part 2): Height transfer and Abel LMCS 2008 EInfty co-continuity
--------------------------------------------------------------------------------

-- | Existential head-size witness for a base predicate @f (mn : rho) e@.
data ExBaseField (f :: SizeEnv -> SExpr -> Type) (rho :: SizeEnv) (e :: SExpr) where
    MkExBaseField ::
        forall f rho e.
        foreach (mn :: Nat) ->
        f (mn : rho) e ->
        ExBaseField f rho e

-- | Transfer finite list height @k0@ from the first witness onto the element predicates of the second.
slistHeightTransfer ::
    (forall (x :: SExpr). pa1 rho1 x -> pa2 rho2 x -> pa3 rho3 x) ->
    SListValFin pa1 k0 rho1 e ->
    SListValFin pa2 k1 rho2 e ->
    SListValFin pa3 k0 rho3 e
slistHeightTransfer _ (SLVNil st0) (SLVNil st1) = SLVNil st1
slistHeightTransfer _ (SLVNil st0) (SLVCons _ _ _ _ st1 _ _) = case sStepsUniqueValue st0 SVNil st1 SVCons of {}
slistHeightTransfer _ (SLVCons _ _ _ _ st0 _ _) (SLVNil st1) = case sStepsUniqueValue st0 SVCons st1 SVNil of {}
slistHeightTransfer fn (SLVCons m0 x xs lt0 st0 rx0 rxs0) (SLVCons _ _ _ _ st1 rx1 rxs1) =
    case sStepsUniqueValue st0 SVCons st1 SVCons of
        Refl -> SLVCons m0 x xs lt0 st1 (fn rx0 rx1) (slistHeightTransfer fn rxs0 rxs1)

-- | Prefix-polymorphic height-transfer relation across three environments @(rhoA, rhoB) -> rhoC@.
type PayloadTransfer :: SSig -> List STy -> SizeEnv -> SizeEnv -> SizeEnv -> Type
data PayloadTransfer sig as rhoA rhoB rhoC where
    PTNil :: PayloadTransfer sig [] rhoA rhoB rhoC
    PTCons ::
        ( forall (e :: SExpr).
          foreach (pre :: SizeEnv) ->
          Red0 sig (shiftSTySizeN (lenEnv pre) a) (appendEnv pre rhoA) e ->
          Red0 sig (shiftSTySizeN (lenEnv pre) a) (appendEnv pre rhoB) e ->
          Red0 sig (shiftSTySizeN (lenEnv pre) a) (appendEnv pre rhoC) e
        ) ->
        PayloadTransfer sig as rhoA rhoB rhoC ->
        PayloadTransfer sig (a : as) rhoA rhoB rhoC

-- | Lift a plain 2-to-1 'Red0' height-transfer morphism to 'PayloadTransfer'.
mkPayloadTransferCons ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (a :: STy) ->
    WfSTy sig Zero SL0 a ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    (forall (e :: SExpr). Red0 sig a rhoA e -> Red0 sig a rhoB e -> Red0 sig a rhoC e) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    PayloadTransfer sig (a : as) rhoA rhoB rhoC
mkPayloadTransferCons sig ws a wa rhoA rhoB rhoC f rest =
    PTCons
        ( \pre rA rB ->
            red0ShiftNFwd
                sig
                ws
                a
                wa
                pre
                rhoC
                (f (red0ShiftNBwd sig ws a wa pre rhoA rA) (red0ShiftNBwd sig ws a wa pre rhoB rB))
        )
        rest

-- | Trivial second-projection 'PayloadTransfer' when @rhoB == rhoC@.
payloadTransferSnd :: foreach (as :: List STy) -> PayloadTransfer sig as rhoA rhoB rhoB
payloadTransferSnd [] = PTNil
payloadTransferSnd (_ : as) = PTCons (\_ _ rB -> rB) (payloadTransferSnd as)

-- | Look up a 'PayloadTransfer' entry at prefix @pre@.
lookupPayloadTransfer ::
    LTNat x arity ->
    lenSTys as :~: arity ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (pre :: SizeEnv) ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (instSTyParams Zero as (EFin Size0) (STVar x))) (appendEnv pre rhoA) e ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (instSTyParams Zero as (EFin Size0) (STVar x))) (appendEnv pre rhoB) e ->
    Red0 sig (shiftSTySizeN (lenEnv pre) (instSTyParams Zero as (EFin Size0) (STVar x))) (appendEnv pre rhoC) e
lookupPayloadTransfer (LESucc LEZero) Refl (PTCons fn _) pre rA rB = fn pre rA rB
lookupPayloadTransfer (LESucc (LESucc lt)) Refl (PTCons _ rest) pre rA rB = lookupPayloadTransfer (LESucc lt) Refl rest pre rA rB

-- | Look up a 'PayloadTransfer' entry under a single outer size @k@.
lookupPayloadTransfer1 ::
    foreach (as :: List STy) (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    LTNat x arity ->
    lenSTys as :~: arity ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (k :: Nat) ->
    Red0 sig (SubstPayloadUnder1 as (STVar x)) (k : rhoA) e ->
    Red0 sig (SubstPayloadUnder1 as (STVar x)) (k : rhoB) e ->
    Red0 sig (SubstPayloadUnder1 as (STVar x)) (k : rhoC) e
lookupPayloadTransfer1 (_ : _) _ _ _ (LESucc LEZero) Refl (PTCons fn _) k rA rB = fn [k] rA rB
lookupPayloadTransfer1 (_ : as) rhoA rhoB rhoC (LESucc (LESucc lt)) Refl (PTCons _ rest) k rA rB =
    lookupPayloadTransfer1 as rhoA rhoB rhoC (LESucc lt) Refl rest k rA rB

-- | Inductive base-predicate height-transfer tree (uniform in @root@).
type MuBinTransfer :: Bin (SizeEnv -> SExpr -> Type) -> MuBinKind -> BinPath -> SizeEnv -> SizeEnv -> SizeEnv -> Type
data MuBinTransfer root k p rhoA rhoB rhoC where
    MBTDeclNil :: MuBinTransfer root (MKDecl []) p rhoA rhoB rhoC
    MBTDeclCons ::
        MuBinTransfer root (MKFields cs) (BPL p) rhoA rhoB rhoC ->
        MuBinTransfer root (MKDecl rest) (BPR p) rhoA rhoB rhoC ->
        MuBinTransfer root (MKDecl ((hasEx, cs) : rest)) p rhoA rhoB rhoC
    MBTFieldsNil :: MuBinTransfer root (MKFields []) p rhoA rhoB rhoC
    MBTFieldsCons ::
        MuBinTransfer root (MKField c) (BPL p) rhoA rhoB rhoC ->
        MuBinTransfer root (MKFields cs) (BPR p) rhoA rhoB rhoC ->
        MuBinTransfer root (MKFields (c : cs)) p rhoA rhoB rhoC
    MBTBaseNoEx ::
        (forall (e :: SExpr). BinAt root p rhoA e -> BinAt root p rhoB e -> BinAt root p rhoC e) ->
        MuBinTransfer root (MKField MCBaseNoEx) p rhoA rhoB rhoC
    MBTBaseEx ::
        (forall (e :: SExpr). foreach (m0 :: Nat) (m1 :: Nat) -> BinAt root p (m0 : rhoA) e -> BinAt root p (m1 : rhoB) e -> BinAt root p (m0 : rhoC) e) ->
        MuBinTransfer root (MKField MCBaseEx) p rhoA rhoB rhoC
    MBTSelf :: MuBinTransfer root (MKField MCSelf) p rhoA rhoB rhoC
    MBTList ::
        MuBinTransfer root (MKField inner) p rhoA rhoB rhoC ->
        MuBinTransfer root (MKField (MCList s inner)) p rhoA rhoB rhoC
    MBTProd ::
        MuBinTransfer root (MKField c1) (BPL p) rhoA rhoB rhoC ->
        MuBinTransfer root (MKField c2) (BPR p) rhoA rhoB rhoC ->
        MuBinTransfer root (MKField (MCProd c1 c2)) p rhoA rhoB rhoC
    MBTArr ::
        (forall (e :: SExpr). BinAt root (BPL p) rhoC e -> BinAt root (BPL p) rhoA e) ->
        (forall (e :: SExpr). BinAt root (BPL p) rhoC e -> BinAt root (BPL p) rhoB e) ->
        MuBinTransfer root (MKField c2) (BPR p) rhoA rhoB rhoC ->
        MuBinTransfer root (MKField (MCArr c2)) p rhoA rhoB rhoC

-- | Project a constructor field-list transfer from 'MuBinTransfer' along 'LookupPath'.
lookupMuBinTransfer ::
    LookupPath cons c base p (hasEx, cs) ->
    MuBinTransfer root (MKDecl cons) base rhoA rhoB rhoC ->
    MuBinTransfer root (MKFields cs) p rhoA rhoB rhoC
lookupMuBinTransfer LPHere (MBTDeclCons relSub _) = relSub
lookupMuBinTransfer (LPThere l) (MBTDeclCons _ relRest) = lookupMuBinTransfer l relRest

-- | Transfer inductive field height and existential witness from the first derivation onto the second.
interpMuTransfer ::
    foreach (m0 :: Nat) (m1 :: Nat) (code :: MuCode) ->
    MuBinTransfer root (MKDecl cons) BPHere rhoA rhoB rhoC ->
    MuBinTransfer root (MKField code) p rhoA rhoB rhoC ->
    InterpMu root d cons k0 m0 p code rhoA e ->
    InterpMu root d cons k1 m1 p code rhoB e ->
    InterpMu root d cons k0 m0 p code rhoC e
interpMuTransfer _ _ MCBaseNoEx _ (MBTBaseNoEx fn) (IMBaseNoEx r0) (IMBaseNoEx r1) = IMBaseNoEx (fn r0 r1)
interpMuTransfer m0 m1 MCBaseEx _ (MBTBaseEx fn) (IMBaseEx r0) (IMBaseEx r1) = IMBaseEx (fn m0 m1 r0 r1)
interpMuTransfer _ _ MCSelf rootRel MBTSelf (IMSelf lt0 rec0) (IMSelf _ rec1) =
    IMSelf lt0 (muValFinTransfer rootRel rec0 rec1)
interpMuTransfer m0 m1 (MCList s inner) rootRel (MBTList localRel) (IMList sl0) (IMList sl1) =
    case s of
        EInfty -> case sl0 of
            SLVInfty l0 slf0 -> case sl1 of
                SLVInfty _ slf1 ->
                    IMList (SLVInfty l0 (slistTransferMu m0 m1 inner rootRel localRel slf0 slf1))
        EFin sf -> case sf of
            Size0 -> case sl0 of
                SLVFin (SLVNil _) -> case sl1 of
                    SLVFin (SLVNil st1) -> IMList (SLVFin (SLVNil st1))
                    SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
                SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
            SVar v -> case v of
                Zero -> case sl0 of
                    SLVFin slf0 -> case sl1 of
                        SLVFin slf1 ->
                            IMList (SLVFin (slistTransferMu m0 m1 inner rootRel localRel slf0 slf1))
                Succ _ -> case sl0 of
                    SLVFin (SLVNil _) -> case sl1 of
                        SLVFin (SLVNil st1) -> IMList (SLVFin (SLVNil st1))
                        SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
                    SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
            SizeUp _ -> case sl0 of
                SLVFin (SLVNil _) -> case sl1 of
                    SLVFin (SLVNil st1) -> IMList (SLVFin (SLVNil st1))
                    SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
                SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
            SizeMax _ _ -> case sl0 of
                SLVFin (SLVNil _) -> case sl1 of
                    SLVFin (SLVNil st1) -> IMList (SLVFin (SLVNil st1))
                    SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
                SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
interpMuTransfer m0 m1 (MCProd c1 c2) rootRel (MBTProd rl rr) (IMProd (MkRedProd ea eb st0 ra0 rb0)) (IMProd (MkRedProd _ _ st1 ra1 rb1)) =
    case sStepsUniqueValue st0 SVPair st1 SVPair of
        Refl -> IMProd (MkRedProd ea eb st1 (interpMuTransfer m0 m1 c1 rootRel rl ra0 ra1) (interpMuTransfer m0 m1 c2 rootRel rr rb0 rb1))
interpMuTransfer m0 m1 (MCArr c2) rootRel (MBTArr fA fB rCod) (IMArr _ fn0) (IMArr norm1 fn1) =
    IMArr norm1 (\x dx -> interpMuTransfer m0 m1 c2 rootRel rCod (fn0 x (fA dx)) (fn1 x (fB dx)))

-- | Direct structural list height transfer inside 'interpMuTransfer'.
slistTransferMu ::
    foreach (m0 :: Nat) (m1 :: Nat) (inner :: MuCode) ->
    MuBinTransfer root (MKDecl cons) BPHere rhoA rhoB rhoC ->
    MuBinTransfer root (MKField inner) p rhoA rhoB rhoC ->
    SListValFin (InterpMu root d cons k0 m0 p inner) l0 rhoA e ->
    SListValFin (InterpMu root d cons k1 m1 p inner) l1 rhoB e ->
    SListValFin (InterpMu root d cons k0 m0 p inner) l0 rhoC e
slistTransferMu _ _ _ _ _ (SLVNil _) (SLVNil st1) = SLVNil st1
slistTransferMu _ _ _ _ _ (SLVNil st0) (SLVCons _ _ _ _ st1 _ _) = case sStepsUniqueValue st0 SVNil st1 SVCons of {}
slistTransferMu _ _ _ _ _ (SLVCons _ _ _ _ st0 _ _) (SLVNil st1) = case sStepsUniqueValue st0 SVCons st1 SVNil of {}
slistTransferMu m0 m1 inner rootRel localRel (SLVCons l' x xs lt0 st0 rx0 rxs0) (SLVCons _ _ _ _ st1 rx1 rxs1) =
    case sStepsUniqueValue st0 SVCons st1 SVCons of
        Refl ->
            SLVCons
                l'
                x
                xs
                lt0
                st1
                (interpMuTransfer m0 m1 inner rootRel localRel rx0 rx1)
                (slistTransferMu m0 m1 inner rootRel localRel rxs0 rxs1)

-- | Pointwise 'interpMuTransfer'.
interpMuFieldsTransfer ::
    foreach (m0 :: Nat) (m1 :: Nat) (codes :: List MuCode) ->
    MuBinTransfer root (MKDecl cons) BPHere rhoA rhoB rhoC ->
    MuBinTransfer root (MKFields codes) p rhoA rhoB rhoC ->
    InterpMuFields root d cons k0 m0 p codes rhoA es ->
    InterpMuFields root d cons k1 m1 p codes rhoB es ->
    InterpMuFields root d cons k0 m0 p codes rhoC es
interpMuFieldsTransfer _ _ [] _ MBTFieldsNil IMFsNil IMFsNil = IMFsNil
interpMuFieldsTransfer m0 m1 (code : codes) rootRel (MBTFieldsCons rf rfs) (IMFsCons x0 xs0) (IMFsCons x1 xs1) =
    IMFsCons (interpMuTransfer m0 m1 code rootRel rf x0 x1) (interpMuFieldsTransfer m0 m1 codes rootRel rfs xs0 xs1)

-- | Transfer finite height @k0@ and existential sizes from @mv0@ onto @mv1@.
muValFinTransfer ::
    MuBinTransfer root (MKDecl cons) BPHere rhoA rhoB rhoC ->
    MuValFin root d cons k0 rhoA e ->
    MuValFin root d cons k1 rhoB e ->
    MuValFin root d cons k0 rhoC e
muValFinTransfer rootRel (MkMuValFinNoEx c codes es lp0 st0 fs0) (MkMuValFinNoEx _ _ _ lp1 st1 fs1) =
    case sStepsUniqueValue st0 SVCon st1 SVCon of
        Refl -> case lookupPathUnique lp0 lp1 of
            (Refl, Refl) ->
                MkMuValFinNoEx c codes es lp0 st1 (interpMuFieldsTransfer Zero Zero codes rootRel (lookupMuBinTransfer lp0 rootRel) fs0 fs1)
muValFinTransfer _ (MkMuValFinNoEx _ _ _ _ st0 _) (MkMuValFinEx _ _ _ _ _ _ st1 _) =
    case sStepsUniqueValue st0 SVCon st1 SVCon of {}
muValFinTransfer _ (MkMuValFinEx _ _ _ _ _ _ st0 _) (MkMuValFinNoEx _ _ _ _ st1 _) =
    case sStepsUniqueValue st0 SVCon st1 SVCon of {}
muValFinTransfer rootRel (MkMuValFinEx c codes m0 es lp0 lt0 st0 fs0) (MkMuValFinEx _ _ m1 _ lp1 _ st1 fs1) =
    case sStepsUniqueValue st0 SVCon st1 SVCon of
        Refl -> case lookupPathUnique lp0 lp1 of
            (Refl, Refl) ->
                MkMuValFinEx c codes m0 es lp0 lt0 st1 (interpMuFieldsTransfer m0 m1 codes rootRel (lookupMuBinTransfer lp0 rootRel) fs0 fs1)

-- | Coinductive base-predicate height-transfer tree (uniform in @root@).
type NuBinTransfer :: Bin (SizeEnv -> SExpr -> Type) -> NuBinKind -> BinPath -> SizeEnv -> SizeEnv -> SizeEnv -> Type
data NuBinTransfer root k p rhoA rhoB rhoC where
    NBTDeclNil :: NuBinTransfer root (NKDecl []) p rhoA rhoB rhoC
    NBTDeclCons ::
        NuBinTransfer root (NKFields cs) (BPL p) rhoA rhoB rhoC ->
        NuBinTransfer root (NKDecl rest) (BPR p) rhoA rhoB rhoC ->
        NuBinTransfer root (NKDecl (cs : rest)) p rhoA rhoB rhoC
    NBTFieldsNil :: NuBinTransfer root (NKFields []) p rhoA rhoB rhoC
    NBTFieldsCons ::
        NuBinTransfer root (NKField c) (BPL p) rhoA rhoB rhoC ->
        NuBinTransfer root (NKFields cs) (BPR p) rhoA rhoB rhoC ->
        NuBinTransfer root (NKFields (c : cs)) p rhoA rhoB rhoC
    NBTBase ::
        (forall (e :: SExpr). foreach (k :: Nat) -> BinAt root p (k : rhoA) e -> BinAt root p (k : rhoB) e -> BinAt root p (k : rhoC) e) ->
        NuBinTransfer root (NKField NCBase) p rhoA rhoB rhoC
    NBTDelaySelf :: NuBinTransfer root (NKField NCDelaySelf) p rhoA rhoB rhoC
    NBTDelayArr ::
        (forall (e :: SExpr). BinAt root p rhoC e -> BinAt root p rhoA e) ->
        (forall (e :: SExpr). BinAt root p rhoC e -> BinAt root p rhoB e) ->
        NuBinTransfer root (NKField NCDelayArr) p rhoA rhoB rhoC

-- | Project a constructor field-list transfer from 'NuBinTransfer' along 'LookupPath'.
lookupNuBinTransfer ::
    LookupPath cons c base p cs ->
    NuBinTransfer root (NKDecl cons) base rhoA rhoB rhoC ->
    NuBinTransfer root (NKFields cs) p rhoA rhoB rhoC
lookupNuBinTransfer LPHere (NBTDeclCons relSub _) = relSub
lookupNuBinTransfer (LPThere l) (NBTDeclCons _ relRest) = lookupNuBinTransfer l relRest

-- | Fuel-bounded height transfer for 'InterpNu'.
interpNuTransfer ::
    foreach (fuel :: Nat) (k :: Nat) ->
    LE k fuel ->
    NuBinTransfer root (NKDecl cons) BPHere rhoA rhoB rhoC ->
    NuBinTransfer root (NKField code) p rhoA rhoB rhoC ->
    InterpNu root d cons k p code rhoA e ->
    InterpNu root d cons k p code rhoB e ->
    InterpNu root d cons k p code rhoC e
interpNuTransfer _ k _ _ (NBTBase fn) (INBase r0) (INBase r1) = INBase (fn k r0 r1)
interpNuTransfer fuel _ leF rootRel NBTDelaySelf (INDelaySelf _ fn0) (INDelaySelf norm1 fn1) =
    INDelaySelf
        norm1
        ( \m ltMK ->
            case fuel of
                Zero -> case notLtZero (ltLeTrans ltMK leF) of {}
                Succ fuel' ->
                    nuValFinTransferBound fuel' m (ltSuccToLe (ltLeTrans ltMK leF)) rootRel (fn0 m ltMK) (fn1 m ltMK)
        )
interpNuTransfer fuel _ leF rootRel (NBTDelayArr fA fB) (INDelayArr _ fn0) (INDelayArr norm1 fn1) =
    INDelayArr
        norm1
        ( \m ltMK ->
            case fuel of
                Zero -> case notLtZero (ltLeTrans ltMK leF) of {}
                Succ fuel' -> case (fn0 m ltMK, fn1 m ltMK) of
                    (MkRedArr _ fa0, MkRedArr normF fa1) ->
                        MkRedArr
                            normF
                            ( \x dx ->
                                nuValFinTransferBound fuel' m (ltSuccToLe (ltLeTrans ltMK leF)) rootRel (fa0 x (fA dx)) (fa1 x (fB dx))
                            )
        )

-- | Pointwise 'interpNuTransfer'.
interpNuFieldsTransfer ::
    foreach (fuel :: Nat) (k :: Nat) ->
    LE k fuel ->
    NuBinTransfer root (NKDecl cons) BPHere rhoA rhoB rhoC ->
    NuBinTransfer root (NKFields codes) p rhoA rhoB rhoC ->
    InterpNuFields root d cons k p codes rhoA es ->
    InterpNuFields root d cons k p codes rhoB es ->
    InterpNuFields root d cons k p codes rhoC es
interpNuFieldsTransfer _ _ _ _ NBTFieldsNil INFsNil INFsNil = INFsNil
interpNuFieldsTransfer fuel k leF rootRel (NBTFieldsCons rf rfs) (INFsCons x0 xs0) (INFsCons x1 xs1) =
    INFsCons (interpNuTransfer fuel k leF rootRel rf x0 x1) (interpNuFieldsTransfer fuel k leF rootRel rfs xs0 xs1)

-- | Fuel-bounded height transfer for 'NuValFin'.
nuValFinTransferBound ::
    foreach (fuel :: Nat) (k :: Nat) ->
    LE k fuel ->
    NuBinTransfer root (NKDecl cons) BPHere rhoA rhoB rhoC ->
    NuValFin root d cons k rhoA e ->
    NuValFin root d cons k rhoB e ->
    NuValFin root d cons k rhoC e
nuValFinTransferBound fuel k leF rootRel (MkNuValFin c codes es lp0 st0 fs0) (MkNuValFin _ _ _ lp1 st1 fs1) =
    case sStepsUniqueValue st0 SVCon st1 SVCon of
        Refl -> case lookupPathUnique lp0 lp1 of
            (Refl, Refl) ->
                MkNuValFin c codes es lp0 st1 (interpNuFieldsTransfer fuel k leF rootRel (lookupNuBinTransfer lp0 rootRel) fs0 fs1)

-- | Height transfer for 'NuValFin' at fixed @k@.
nuValFinTransfer ::
    foreach (k :: Nat) ->
    NuBinTransfer root (NKDecl cons) BPHere rhoA rhoB rhoC ->
    NuValFin root d cons k rhoA e ->
    NuValFin root d cons k rhoB e ->
    NuValFin root d cons k rhoC e
nuValFinTransfer k rootRel nv0 nv1 = nuValFinTransferBound k k (leRefl k) rootRel nv0 nv1

-- | Height transfer for depth-0 'PosSTy' across 'PayloadTransfer'.
posTransfer0 ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (f :: STy) ->
    PosSTy sig d Zero arity f ->
    Red0 sig (instSTyParams Zero as (EFin Size0) f) rhoA e ->
    Red0 sig (instSTyParams Zero as (EFin Size0) f) rhoB e ->
    Red0 sig (instSTyParams Zero as (EFin Size0) f) rhoC e
posTransfer0 _ _ _ _ _ _ eqLen _ _ _ _ pt (STVar _) (PSTVar lt) rA rB = lookupPayloadTransfer lt eqLen pt [] rA rB
posTransfer0 _ _ _ _ _ _ _ _ _ _ _ _ STUnit PSTUnit _ rB = redUnitCast rB
posTransfer0 _ _ _ _ _ _ _ _ _ _ _ _ STBool PSTBool _ rB = redBoolCast rB
posTransfer0 _ _ _ _ _ _ _ _ _ _ _ _ STNat PSTNat _ rB = redNatCast rB
posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (STProd a b) (PSTProd pa pb) rA rB =
    zipRedProd
        (\x0 x1 -> posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt a pa x0 x1)
        (\x0 x1 -> posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt b pb x0 x1)
        rA
        rB
posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (STArr a b) (PSTArr pa pb) rA rB =
    case posZeroNoArgs Zero as (EFin Size0) pa of
        Refl -> case (rA, rB) of
            (MkRedArr _ fn0, MkRedArr norm1 fn1) ->
                MkRedArr
                    norm1
                    ( \x rx ->
                        posTransfer0
                            sig
                            ws
                            bound
                            d
                            leD
                            as
                            eqLen
                            was
                            rhoA
                            rhoB
                            rhoC
                            pt
                            b
                            pb
                            (fn0 x (posZeroEnvIndep sig ws bound d leD a pa rhoC rhoA rx))
                            (fn1 x (posZeroEnvIndep sig ws bound d leD a pa rhoC rhoB rx))
                    )
posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (STList s a) (PSTList fs pa) rA rB =
    case fs of
        FSZero -> case (rA, rB) of
            (MkSListVal (SLVFin sl0), MkSListVal (SLVFin sl1)) ->
                MkSListVal (SLVFin (slistHeightTransfer (\x0 x1 -> posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt a pa x0 x1) sl0 sl1))
        FSInfty -> case (rA, rB) of
            (MkSListVal (SLVInfty l0 sl0), MkSListVal (SLVInfty _ sl1)) ->
                MkSListVal (SLVInfty l0 (slistHeightTransfer (\x0 x1 -> posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt a pa x0 x1) sl0 sl1))
        FSVar lt -> case notLtZero lt of {}
posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (STMu d' s xs) (PSTMu lt ld fs eqL pxs) rA rB =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysParamsZero Zero as (EFin Size0) pxs of
                    Refl ->
                        let xs1 = instSTysParams Zero as (EFin Size0) xs
                            wxs1 = wfInstPosSTys Zero as (EFin Size0) eqLen was pxs
                            ptXs = posTransfer0List sig ws bound d leD as eqLen was rhoA rhoB rhoC pt xs pxs
                            rel = muDeclTransfer sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 eqL wxs1 rhoA rhoB rhoC ptXs (lookupDeclCons sig d') wfCons
                         in case fs of
                                FSZero -> case (rA, rB) of
                                    (MkMuVal (MuFin mv0), MkMuVal (MuFin mv1)) -> MkMuVal (MuFin (muValFinTransfer rel mv0 mv1))
                                FSInfty -> case (rA, rB) of
                                    (MkMuVal (MuInfty l0 mv0), MkMuVal (MuInfty _ mv1)) -> MkMuVal (MuInfty l0 (muValFinTransfer rel mv0 mv1))
                                FSVar lt0 -> case notLtZero lt0 of {}
posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (STNu d' s xs) (PSTNu lt ld fs eqL pxs) rA rB =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysParamsZero Zero as (EFin Size0) pxs of
                    Refl ->
                        let xs1 = instSTysParams Zero as (EFin Size0) xs
                            wxs1 = wfInstPosSTys Zero as (EFin Size0) eqLen was pxs
                            ptXs = posTransfer0List sig ws bound d leD as eqLen was rhoA rhoB rhoC pt xs pxs
                            rel = nuDeclTransfer sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 eqL wxs1 rhoA rhoB rhoC ptXs (lookupDeclCons sig d') wfCons
                         in case fs of
                                FSZero -> case (rA, rB) of
                                    (MkNuVal (NuFin nv0), MkNuVal (NuFin nv1)) -> MkNuVal (NuFin (nuValFinTransfer Zero rel nv0 nv1))
                                FSInfty -> case (rA, rB) of
                                    (MkNuVal (NuInfty fn0), MkNuVal (NuInfty fn1)) -> MkNuVal (NuInfty (\k -> nuValFinTransfer k rel (fn0 k) (fn1 k)))
                                FSVar lt0 -> case notLtZero lt0 of {}

-- | Pointwise 'posTransfer0' building a 'PayloadTransfer'.
posTransfer0List ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (xs :: List STy) ->
    PosSTys sig d Zero arity xs ->
    PayloadTransfer sig (instSTysParams Zero as (EFin Size0) xs) rhoA rhoB rhoC
posTransfer0List _ _ _ _ _ _ _ _ _ _ _ _ [] PSTsNil = PTNil
posTransfer0List sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (x : xs) (PSTsCons px pxs) =
    let wx = wfInstPosSTy Zero as (EFin Size0) eqLen was px
     in mkPayloadTransferCons
            sig
            ws
            (instSTyParams Zero as (EFin Size0) x)
            wx
            rhoA
            rhoB
            rhoC
            (\x0 x1 -> posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt x px x0 x1)
            (posTransfer0List sig ws bound d leD as eqLen was rhoA rhoB rhoC pt xs pxs)

-- | Height transfer for depth-1 'PosSTy' at fixed outer size @k@.
posTransfer1Fixed ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (k :: Nat) (f :: STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    Red0 sig (SubstPayloadUnder1 as f) (k : rhoA) e ->
    Red0 sig (SubstPayloadUnder1 as f) (k : rhoB) e ->
    Red0 sig (SubstPayloadUnder1 as f) (k : rhoC) e
posTransfer1Fixed _ _ _ _ _ as eqLen _ rhoA rhoB rhoC pt k (STVar _) (PSTVar lt) rA rB =
    lookupPayloadTransfer1 as rhoA rhoB rhoC lt eqLen pt k rA rB
posTransfer1Fixed _ _ _ _ _ _ _ _ _ _ _ _ _ STUnit PSTUnit _ rB = redUnitCast rB
posTransfer1Fixed _ _ _ _ _ _ _ _ _ _ _ _ _ STBool PSTBool _ rB = redBoolCast rB
posTransfer1Fixed _ _ _ _ _ _ _ _ _ _ _ _ _ STNat PSTNat _ rB = redNatCast rB
posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k (STProd a b) (PSTProd pa pb) rA rB =
    zipRedProd
        (\x0 x1 -> posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k a pa x0 x1)
        (\x0 x1 -> posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k b pb x0 x1)
        rA
        rB
posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k (STArr a b) (PSTArr pa pb) rA rB =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pa of
        Refl -> case (rA, rB) of
            (MkRedArr _ fn0, MkRedArr norm1 fn1) ->
                MkRedArr
                    norm1
                    ( \x rx ->
                        posTransfer1Fixed
                            sig
                            ws
                            bound
                            d
                            leD
                            as
                            eqLen
                            was
                            rhoA
                            rhoB
                            rhoC
                            pt
                            k
                            b
                            pb
                            (fn0 x (posZeroEnvIndep sig ws bound d leD a pa (k : rhoC) (k : rhoA) rx))
                            (fn1 x (posZeroEnvIndep sig ws bound d leD a pa (k : rhoC) (k : rhoB) rx))
                    )
posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k (STList s a) (PSTList fs pa) rA rB =
    case fs of
        FSZero -> case (rA, rB) of
            (MkSListVal (SLVFin sl0), MkSListVal (SLVFin sl1)) ->
                MkSListVal (SLVFin (slistHeightTransfer (\x0 x1 -> posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k a pa x0 x1) sl0 sl1))
        FSInfty -> case (rA, rB) of
            (MkSListVal (SLVInfty l0 sl0), MkSListVal (SLVInfty _ sl1)) ->
                MkSListVal (SLVInfty l0 (slistHeightTransfer (\x0 x1 -> posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k a pa x0 x1) sl0 sl1))
        FSVar (LESucc LEZero) -> case (rA, rB) of
            (MkSListVal (SLVFin sl0), MkSListVal (SLVFin sl1)) ->
                MkSListVal (SLVFin (slistHeightTransfer (\x0 x1 -> posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k a pa x0 x1) sl0 sl1))
posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k (STMu d' s xs) (PSTMu lt ld fs eqL pxs) rA rB =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pxs of
                    Refl -> case lenShiftSTysSizeRaw Zero as of
                        Refl ->
                            let xs1 = instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs
                                wxs1 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs
                                ptXs = posTransfer1FixedList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k xs pxs
                                rel = muDeclTransfer sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 eqL wxs1 (k : rhoA) (k : rhoB) (k : rhoC) ptXs (lookupDeclCons sig d') wfCons
                             in case fs of
                                    FSZero -> case (rA, rB) of
                                        (MkMuVal (MuFin mv0), MkMuVal (MuFin mv1)) -> MkMuVal (MuFin (muValFinTransfer rel mv0 mv1))
                                    FSInfty -> case (rA, rB) of
                                        (MkMuVal (MuInfty l0 mv0), MkMuVal (MuInfty _ mv1)) -> MkMuVal (MuInfty l0 (muValFinTransfer rel mv0 mv1))
                                    FSVar (LESucc LEZero) -> case (rA, rB) of
                                        (MkMuVal (MuFin mv0), MkMuVal (MuFin mv1)) -> MkMuVal (MuFin (muValFinTransfer rel mv0 mv1))
posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k (STNu d' s xs) (PSTNu lt ld fs eqL pxs) rA rB =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pxs of
                    Refl -> case lenShiftSTysSizeRaw Zero as of
                        Refl ->
                            let xs1 = instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs
                                wxs1 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs
                                ptXs = posTransfer1FixedList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k xs pxs
                                rel = nuDeclTransfer sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 eqL wxs1 (k : rhoA) (k : rhoB) (k : rhoC) ptXs (lookupDeclCons sig d') wfCons
                             in case fs of
                                    FSZero -> case (rA, rB) of
                                        (MkNuVal (NuFin nv0), MkNuVal (NuFin nv1)) -> MkNuVal (NuFin (nuValFinTransfer Zero rel nv0 nv1))
                                    FSInfty -> case (rA, rB) of
                                        (MkNuVal (NuInfty fn0), MkNuVal (NuInfty fn1)) -> MkNuVal (NuInfty (\m -> nuValFinTransfer m rel (fn0 m) (fn1 m)))
                                    FSVar (LESucc LEZero) -> case (rA, rB) of
                                        (MkNuVal (NuFin nv0), MkNuVal (NuFin nv1)) -> MkNuVal (NuFin (nuValFinTransfer k rel nv0 nv1))

-- | Pointwise 'posTransfer1Fixed' building a 'PayloadTransfer'.
posTransfer1FixedList ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (k :: Nat) (xs :: List STy) ->
    PosSTys sig d (Succ Zero) arity xs ->
    PayloadTransfer sig (instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs) (k : rhoA) (k : rhoB) (k : rhoC)
posTransfer1FixedList _ _ _ _ _ _ _ _ _ _ _ _ _ [] PSTsNil = PTNil
posTransfer1FixedList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k (x : xs) (PSTsCons px pxs) =
    let wx = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) (case lenShiftSTysSizeRaw Zero as of Refl -> eqLen) (wfShiftSTysSize Zero was) px
     in mkPayloadTransferCons
            sig
            ws
            (instSTyParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) x)
            wx
            (k : rhoA)
            (k : rhoB)
            (k : rhoC)
            (\x0 x1 -> posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k x px x0 x1)
            (posTransfer1FixedList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k xs pxs)

-- | Height transfer for covariant depth-1 'PosSTy' replacing existential size @m1@ with @m0@.
posHeightTransfer ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (m0 :: Nat) (m1 :: Nat) (f :: STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    isCovariant (sizePolOf Zero f) :~: True ->
    Red0 sig (SubstPayloadUnder1 as f) (m0 : rhoA) e ->
    Red0 sig (SubstPayloadUnder1 as f) (m1 : rhoB) e ->
    Red0 sig (SubstPayloadUnder1 as f) (m0 : rhoC) e
posHeightTransfer sig ws _ _ _ as eqLen was rhoA rhoB rhoC pt m0 m1 (STVar x) (PSTVar lt) _ r0 r1 =
    case nthShiftSTysSize Zero as lt eqLen of
        Refl ->
            let wa = wfNthSTy lt eqLen was
                a0 = red0ShiftBwd sig ws (nthSTy as x) wa Zero m0 rhoA r0
                a1 = red0ShiftBwd sig ws (nthSTy as x) wa Zero m1 rhoB r1
             in red0ShiftFwd sig ws (nthSTy as x) wa Zero m0 rhoC (lookupPayloadTransfer lt eqLen pt [] a0 a1)
posHeightTransfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ STUnit PSTUnit _ _ r1 = redUnitCast r1
posHeightTransfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ STBool PSTBool _ _ r1 = redBoolCast r1
posHeightTransfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ STNat PSTNat _ _ r1 = redNatCast r1
posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (STProd a b) (PSTProd pa pb) eqCov r0 r1 =
    case isCovJoin (sizePolOf Zero a) (sizePolOf Zero b) eqCov of
        (eqA, eqB) ->
            zipRedProd
                (\x0 x1 -> posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 a pa eqA x0 x1)
                (\x0 x1 -> posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 b pb eqB x0 x1)
                r0
                r1
posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (STArr a b) (PSTArr pa pb) eqCov r0 r1 =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pa of
        Refl -> case posZeroPolIrr Zero pa of
            Refl -> case (r0, r1) of
                (MkRedArr _ fn0, MkRedArr norm1 fn1) ->
                    MkRedArr
                        norm1
                        ( \x rx ->
                            posHeightTransfer
                                sig
                                ws
                                bound
                                d
                                leD
                                as
                                eqLen
                                was
                                rhoA
                                rhoB
                                rhoC
                                pt
                                m0
                                m1
                                b
                                pb
                                eqCov
                                (fn0 x (posZeroEnvIndep sig ws bound d leD a pa (m0 : rhoC) (m0 : rhoA) rx))
                                (fn1 x (posZeroEnvIndep sig ws bound d leD a pa (m0 : rhoC) (m1 : rhoB) rx))
                        )
posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (STList s a) (PSTList fs pa) eqCov r0 r1 =
    case fs of
        FSZero -> case (r0, r1) of
            (MkSListVal (SLVFin sl0), MkSListVal (SLVFin sl1)) ->
                MkSListVal (SLVFin (slistHeightTransfer (\x0 x1 -> posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 a pa eqCov x0 x1) sl0 sl1))
        FSInfty -> case (r0, r1) of
            (MkSListVal (SLVInfty l0 sl0), MkSListVal (SLVInfty _ sl1)) ->
                MkSListVal (SLVInfty l0 (slistHeightTransfer (\x0 x1 -> posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 a pa eqCov x0 x1) sl0 sl1))
        FSVar (LESucc LEZero) -> case isCovJoin Pos (sizePolOf Zero a) eqCov of
            (_, eqA) -> case (r0, r1) of
                (MkSListVal (SLVFin sl0), MkSListVal (SLVFin sl1)) ->
                    MkSListVal (SLVFin (slistHeightTransfer (\x0 x1 -> posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 a pa eqA x0 x1) sl0 sl1))
posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (STMu d' s xs) (PSTMu lt ld fs eqL pxs) eqCov r0 r1 =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case fs of
            FSZero -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero as of
                            Refl -> case (r0, r1) of
                                (MkMuVal (MuFin mv0), MkMuVal (MuFin mv1)) ->
                                    MkMuVal
                                        ( MuFin
                                            ( muValFinTransfer
                                                ( muDeclTransfer
                                                    sig
                                                    ws
                                                    bound'
                                                    d'
                                                    (ltSuccToLe (ltLeTrans lt leD))
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs)
                                                    eqL
                                                    (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                    (m0 : rhoA)
                                                    (m1 : rhoB)
                                                    (m0 : rhoC)
                                                    (posHeightTransferList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 xs pxs eqCov)
                                                    (lookupDeclCons sig d')
                                                    wfCons
                                                )
                                                mv0
                                                mv1
                                            )
                                        )
            FSInfty -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero as of
                            Refl -> case (r0, r1) of
                                (MkMuVal (MuInfty l0 mv0), MkMuVal (MuInfty _ mv1)) ->
                                    MkMuVal
                                        ( MuInfty
                                            l0
                                            ( muValFinTransfer
                                                ( muDeclTransfer
                                                    sig
                                                    ws
                                                    bound'
                                                    d'
                                                    (ltSuccToLe (ltLeTrans lt leD))
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs)
                                                    eqL
                                                    (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                    (m0 : rhoA)
                                                    (m1 : rhoB)
                                                    (m0 : rhoC)
                                                    (posHeightTransferList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 xs pxs eqCov)
                                                    (lookupDeclCons sig d')
                                                    wfCons
                                                )
                                                mv0
                                                mv1
                                            )
                                        )
            FSVar (LESucc LEZero) -> case isCovJoin Pos (sizePolOfList Zero xs) eqCov of
                (_, eqXs) -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pxs of
                            Refl -> case lenShiftSTysSizeRaw Zero as of
                                Refl -> case (r0, r1) of
                                    (MkMuVal (MuFin mv0), MkMuVal (MuFin mv1)) ->
                                        MkMuVal
                                            ( MuFin
                                                ( muValFinTransfer
                                                    ( muDeclTransfer
                                                        sig
                                                        ws
                                                        bound'
                                                        d'
                                                        (ltSuccToLe (ltLeTrans lt leD))
                                                        (instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs)
                                                        eqL
                                                        (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                        (m0 : rhoA)
                                                        (m1 : rhoB)
                                                        (m0 : rhoC)
                                                        (posHeightTransferList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 xs pxs eqXs)
                                                        (lookupDeclCons sig d')
                                                        wfCons
                                                    )
                                                    mv0
                                                    mv1
                                                )
                                            )
posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (STNu d' s xs) (PSTNu lt ld fs eqL pxs) eqCov r0 r1 =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case fs of
            FSZero -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero as of
                            Refl -> case (r0, r1) of
                                (MkNuVal (NuFin nv0), MkNuVal (NuFin nv1)) ->
                                    MkNuVal
                                        ( NuFin
                                            ( nuValFinTransfer
                                                Zero
                                                ( nuDeclTransfer
                                                    sig
                                                    ws
                                                    bound'
                                                    d'
                                                    (ltSuccToLe (ltLeTrans lt leD))
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs)
                                                    eqL
                                                    (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                    (m0 : rhoA)
                                                    (m1 : rhoB)
                                                    (m0 : rhoC)
                                                    (posHeightTransferList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 xs pxs eqCov)
                                                    (lookupDeclCons sig d')
                                                    wfCons
                                                )
                                                nv0
                                                nv1
                                            )
                                        )
            FSInfty -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero as of
                            Refl -> case (r0, r1) of
                                (MkNuVal (NuInfty fn0), MkNuVal (NuInfty fn1)) ->
                                    MkNuVal
                                        ( NuInfty
                                            ( \k ->
                                                nuValFinTransfer
                                                    k
                                                    ( nuDeclTransfer
                                                        sig
                                                        ws
                                                        bound'
                                                        d'
                                                        (ltSuccToLe (ltLeTrans lt leD))
                                                        (instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs)
                                                        eqL
                                                        (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                        (m0 : rhoA)
                                                        (m1 : rhoB)
                                                        (m0 : rhoC)
                                                        (posHeightTransferList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 xs pxs eqCov)
                                                        (lookupDeclCons sig d')
                                                        wfCons
                                                    )
                                                    (fn0 k)
                                                    (fn1 k)
                                            )
                                        )
            FSVar (LESucc LEZero) -> case isCovJoin Neg (sizePolOfList Zero xs) eqCov of
                (bad, _) -> case bad of {}

-- | Pointwise 'posHeightTransfer' building a 'PayloadTransfer'.
posHeightTransferList ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (m0 :: Nat) (m1 :: Nat) (xs :: List STy) ->
    PosSTys sig d (Succ Zero) arity xs ->
    isCovariant (sizePolOfList Zero xs) :~: True ->
    PayloadTransfer sig (instSTysParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) xs) (m0 : rhoA) (m1 : rhoB) (m0 : rhoC)
posHeightTransferList _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] PSTsNil _ = PTNil
posHeightTransferList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (x : xs) (PSTsCons px pxs) eqCov =
    case isCovJoin (sizePolOf Zero x) (sizePolOfList Zero xs) eqCov of
        (eqX, eqXs) ->
            let wx = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) (case lenShiftSTysSizeRaw Zero as of Refl -> eqLen) (wfShiftSTysSize Zero was) px
             in mkPayloadTransferCons
                    sig
                    ws
                    (instSTyParams (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) x)
                    wx
                    (m0 : rhoA)
                    (m1 : rhoB)
                    (m0 : rhoC)
                    (\x0 x1 -> posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 x px eqX x0 x1)
                    (posHeightTransferList sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 xs pxs eqXs)

-- | Height transfer for a non-recursive existential inductive field (@mentionsDecl d f ~ False@).
muFieldNonRecTransfer ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (m0 :: Nat) (m1 :: Nat) (f :: STy) ->
    MuFieldOk sig d arity True f ->
    mentionsDecl d f :~: False ->
    Red0 sig (SubstPayloadUnder1 as f) (m0 : rhoA) e ->
    Red0 sig (SubstPayloadUnder1 as f) (m1 : rhoB) e ->
    Red0 sig (SubstPayloadUnder1 as f) (m0 : rhoC) e
muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 f (MFBaseEx eqCov pf) _ r0 r1 =
    posHeightTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 f pf eqCov r0 r1
muFieldNonRecTransfer _ _ _ d _ _ _ _ _ _ _ _ _ _ _ MFSelf eqFalse _ _ =
    case eqNatRefl d of Refl -> case eqFalse of {}
muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (STList s inner) (MFListSelf fs pin) eqFalse r0 r1 =
    case fs of
        FSZero -> case (r0, r1) of
            (MkSListVal (SLVFin sl0), MkSListVal (SLVFin sl1)) ->
                MkSListVal (SLVFin (slistHeightTransfer (\x0 x1 -> muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 inner pin eqFalse x0 x1) sl0 sl1))
        FSInfty -> case (r0, r1) of
            (MkSListVal (SLVInfty l0 sl0), MkSListVal (SLVInfty _ sl1)) ->
                MkSListVal (SLVInfty l0 (slistHeightTransfer (\x0 x1 -> muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 inner pin eqFalse x0 x1) sl0 sl1))
        FSVar (LESucc LEZero) -> case (r0, r1) of
            (MkSListVal (SLVFin sl0), MkSListVal (SLVFin sl1)) ->
                MkSListVal (SLVFin (slistHeightTransfer (\x0 x1 -> muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 inner pin eqFalse x0 x1) sl0 sl1))
muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (STProd a b) (MFProd pa pb) eqFalse r0 r1 =
    case orBoolFalseL (mentionsDecl d a) (mentionsDecl d b) eqFalse of
        (eqA, eqB) ->
            zipRedProd
                (\x0 x1 -> muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 a pa eqA x0 x1)
                (\x0 x1 -> muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 b pb eqB x0 x1)
                r0
                r1
muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 (STArr a b) (MFArr pa pb) eqFalse r0 r1 =
    case posNoSelf pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as) (EFin Size0) pa of
            Refl -> case (r0, r1) of
                (MkRedArr _ fn0, MkRedArr norm1 fn1) ->
                    MkRedArr
                        norm1
                        ( \x rx ->
                            muFieldNonRecTransfer
                                sig
                                ws
                                bound
                                d
                                leD
                                as
                                eqLen
                                was
                                rhoA
                                rhoB
                                rhoC
                                pt
                                m0
                                m1
                                b
                                pb
                                eqFalse
                                (fn0 x (posZeroEnvIndep sig ws bound d leD a pa (m0 : rhoC) (m0 : rhoA) rx))
                                (fn1 x (posZeroEnvIndep sig ws bound d leD a pa (m0 : rhoC) (m1 : rhoB) rx))
                        )

-- | Build 'MuBinTransfer' for all constructors of an inductive declaration @d@ at root 'BPHere'.
muDeclTransfer ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig InductiveDecl d arity cons ->
    MuBinTransfer (Red0Bin sig (muConsTree d as cons)) (MKDecl (muConsCodes d cons)) BPHere rhoA rhoB rhoC
muDeclTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt cons wfCons =
    muDeclTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt cons wfCons Refl

-- | Path-parameterized builder for 'muDeclTransfer'.
muDeclTransferAt ::
    forall root p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig InductiveDecl d arity cons ->
    BinSub root p :~: Red0Bin sig (muConsTree d as cons) ->
    MuBinTransfer root (MKDecl (muConsCodes d cons)) p rhoA rhoB rhoC
muDeclTransferAt _ _ _ _ _ _ _ _ _ _ _ _ [] WfSConsNil _ = MBTDeclNil
muDeclTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (MkSCon hasEx fs : cons) (WfSConsCons (WfSMuCon mfs) rest) Refl =
    MBTDeclCons
        (muFieldsTransferAt @root @(BPL p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt hasEx fs mfs Refl)
        (muDeclTransferAt @root @(BPR p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt cons rest Refl)

-- | Build 'MuBinTransfer' for one inductive constructor's fields at path @p@.
muFieldsTransferAt ::
    forall root p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (hasEx :: Bool) (fs :: List STy) ->
    MuFieldsOk sig d arity hasEx fs ->
    BinSub root p :~: Red0Bin sig (muFieldsTree d hasEx as fs) ->
    MuBinTransfer root (MKFields (muFieldsCodes d hasEx fs)) p rhoA rhoB rhoC
muFieldsTransferAt _ _ _ _ _ _ _ _ _ _ _ _ _ [] MFsNil _ = MBTFieldsNil
muFieldsTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt hasEx (f : fs) (MFsCons mf mfs) Refl =
    MBTFieldsCons
        (muFieldTransferAt @root @(BPL p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt hasEx f mf Refl)
        (muFieldsTransferAt @root @(BPR p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt hasEx fs mfs Refl)

-- | Build 'MuBinTransfer' for one inductive field at path @p@.
muFieldTransferAt ::
    forall root p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (hasEx :: Bool) (f :: STy) ->
    MuFieldOk sig d arity hasEx f ->
    BinSub root p :~: Red0Bin sig (muFieldTree d hasEx as f) ->
    MuBinTransfer root (MKField (muFieldCode d hasEx f)) p rhoA rhoB rhoC

-- | Recursive branch of 'muFieldTransferAt' when @mentionsDecl d f :~: True@.
muFieldTransferTrueAt ::
    forall root p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (f :: STy) ->
    MuFieldOk sig d arity True f ->
    mentionsDecl d f :~: True ->
    BinSub root p :~: Red0Bin sig (muFieldTreeIf True d as f) ->
    MuBinTransfer root (MKField (muFieldCodeIf True d f)) p rhoA rhoB rhoC
muFieldTransferTrueAt _ _ _ _ _ _ _ _ _ _ _ _ _ (MFBaseEx _ pf) eqTrue _ =
    case posNoSelf pf of Refl -> case eqTrue of {}
muFieldTransferTrueAt _ _ _ _ _ _ _ _ _ _ _ _ _ MFSelf _ _ = MBTSelf
muFieldTransferTrueAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (STList _ inner) (MFListSelf _ pin) _ Refl =
    MBTList (muFieldTransferAt @root @p sig ws bound d leD as eqLen was rhoA rhoB rhoC pt True inner pin Refl)
muFieldTransferTrueAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (STProd x y) (MFProd pa pb) _ Refl =
    MBTProd
        (muFieldTransferAt @root @(BPL p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt True x pa Refl)
        (muFieldTransferAt @root @(BPR p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt True y pb Refl)
muFieldTransferTrueAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (STArr x y) (MFArr pa pb) _ Refl =
    MBTArr
        (posZeroEnvIndep sig ws bound d leD x pa rhoC rhoA)
        (posZeroEnvIndep sig ws bound d leD x pa rhoC rhoB)
        (muFieldTransferAt @root @(BPR p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt True y pb Refl)

muFieldTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt False f (MFBase pf) Refl =
    MBTBaseNoEx (\r0 r1 -> posTransfer0 sig ws bound d leD as eqLen was rhoA rhoB rhoC pt f pf r0 r1)
muFieldTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt True f mf eq1 =
    inspectBool
        (mentionsDecl d f)
        ( \eqFalse -> case eqFalse of
            Refl -> case eq1 of
                Refl -> MBTBaseEx (\m0 m1 r0 r1 -> muFieldNonRecTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt m0 m1 f mf eqFalse r0 r1)
        )
        ( \eqTrue -> case eqTrue of
            Refl -> muFieldTransferTrueAt @root @p sig ws bound d leD as eqLen was rhoA rhoB rhoC pt f mf eqTrue eq1
        )

-- | Build 'NuBinTransfer' for all constructors of a coinductive declaration @d@ at root 'BPHere'.
nuDeclTransfer ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    NuBinTransfer (Red0Bin sig (nuConsTree as cons)) (NKDecl (nuConsCodes cons)) BPHere rhoA rhoB rhoC
nuDeclTransfer sig ws bound d leD as eqLen was rhoA rhoB rhoC pt cons wfCons =
    nuDeclTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt cons wfCons Refl

-- | Path-parameterized builder for 'nuDeclTransfer'.
nuDeclTransferAt ::
    forall root p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    BinSub root p :~: Red0Bin sig (nuConsTree as cons) ->
    NuBinTransfer root (NKDecl (nuConsCodes cons)) p rhoA rhoB rhoC
nuDeclTransferAt _ _ _ _ _ _ _ _ _ _ _ _ [] WfSConsNil _ = NBTDeclNil
nuDeclTransferAt _ _ _ _ _ _ _ _ _ _ _ _ (MkSCon True _ : _) (WfSConsCons wfc _) _ = case wfc of {}
nuDeclTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (MkSCon False fs : cons) (WfSConsCons (WfSNuCon nfs) rest) Refl =
    NBTDeclCons
        (nuFieldsTransferAt @root @(BPL p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt fs nfs Refl)
        (nuDeclTransferAt @root @(BPR p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt cons rest Refl)

-- | Build 'NuBinTransfer' for one coinductive constructor's fields at path @p@.
nuFieldsTransferAt ::
    forall root p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (fs :: List STy) ->
    NuFieldsOk sig d arity fs ->
    BinSub root p :~: Red0Bin sig (nuFieldsTree as fs) ->
    NuBinTransfer root (NKFields (nuFieldsCodes fs)) p rhoA rhoB rhoC
nuFieldsTransferAt _ _ _ _ _ _ _ _ _ _ _ _ [] NFsNil _ = NBTFieldsNil
nuFieldsTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt (f : fs) (NFsCons nf nfs) Refl =
    NBTFieldsCons
        (nuFieldTransferAt @root @(BPL p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt f nf Refl)
        (nuFieldsTransferAt @root @(BPR p) sig ws bound d leD as eqLen was rhoA rhoB rhoC pt fs nfs Refl)

-- | Build 'NuBinTransfer' for one coinductive field at path @p@.
nuFieldTransferAt ::
    forall root p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as :: List STy) ->
    lenSTys as :~: arity ->
    WfSTys sig Zero as ->
    foreach (rhoA :: SizeEnv) (rhoB :: SizeEnv) (rhoC :: SizeEnv) ->
    PayloadTransfer sig as rhoA rhoB rhoC ->
    foreach (f :: STy) ->
    NuFieldOk sig d arity f ->
    BinSub root p :~: Red0Bin sig (nuFieldTree as f) ->
    NuBinTransfer root (NKField (nuFieldCode f)) p rhoA rhoB rhoC
nuFieldTransferAt sig ws bound d leD as eqLen was rhoA rhoB rhoC pt f (NFBase _ pf) eq1 =
    case posNoDelayed @as pf of
        Refl -> case posNoDelayedCode pf of
            Refl -> case eq1 of
                Refl -> NBTBase (\k r0 r1 -> posTransfer1Fixed sig ws bound d leD as eqLen was rhoA rhoB rhoC pt k f pf r0 r1)
nuFieldTransferAt _ _ _ _ _ _ _ _ _ _ _ _ _ NFDelaySelf _ = NBTDelaySelf
nuFieldTransferAt sig ws bound d leD _ _ _ rhoA rhoB rhoC _ (STDelayed _ (STArr a _)) (NFDelayArr pa) Refl =
    NBTDelayArr
        (posZeroEnvIndep sig ws bound d leD a pa rhoC rhoA)
        (posZeroEnvIndep sig ws bound d leD a pa rhoC rhoB)

--------------------------------------------------------------------------------
-- Layer B (part 3): Co-continuity at EInfty (posContraToInfty)
--------------------------------------------------------------------------------

-- | Co-continuity of finite-skeleton sized lists parameterized by prefix @pre@.
slistInftyCoCont ::
    forall pa pb k0 e.
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    (forall (x :: SExpr). (foreach (n :: Nat) -> pa (appendEnv pre (n : rho)) x) -> pb (appendEnv pre rho) x) ->
    SListValFin pa k0 (appendEnv pre (Zero : rho)) e ->
    (foreach (n :: Nat) -> SListValOrd pa Infty (appendEnv pre (n : rho)) e) ->
    SListValFin pb k0 (appendEnv pre rho) e
slistInftyCoCont _ _ _ (SLVNil st) _ = SLVNil st
slistInftyCoCont pre rho fnHead (SLVCons m0 x xs lt0 st0 _ rxs0) fnAll =
    SLVCons
        m0
        x
        xs
        lt0
        st0
        ( fnHead
            ( \n -> case fnAll n of
                SLVInfty _ sln -> case sln of
                    SLVNil stn -> case sStepsUniqueValue st0 SVCons stn SVNil of {}
                    SLVCons _ _ _ _ stn rxn _ -> case sStepsUniqueValue st0 SVCons stn SVCons of
                        Refl -> rxn
            )
        )
        ( slistInftyCoCont
            pre
            rho
            fnHead
            rxs0
            ( \n -> case fnAll n of
                SLVInfty _ sln -> case sln of
                    SLVNil stn -> case sStepsUniqueValue st0 SVCons stn SVNil of {}
                    SLVCons mn _ _ _ stn _ rxsn -> case sStepsUniqueValue st0 SVCons stn SVCons of
                        Refl -> SLVInfty mn rxsn
            )
        )

-- | Co-continuity morphism tree for inductive constructors parameterized by prefix @pre@ (uniform in @root1@, @root2@).
type MuBinCoCont :: Bin (SizeEnv -> SExpr -> Type) -> Bin (SizeEnv -> SExpr -> Type) -> MuBinKind -> BinPath -> SizeEnv -> SizeEnv -> Type
data MuBinCoCont root1 root2 k p pre rho where
    MBCCDeclNil :: MuBinCoCont root1 root2 (MKDecl []) p pre rho
    MBCCDeclCons ::
        MuBinCoCont root1 root2 (MKFields cs) (BPL p) pre rho ->
        MuBinCoCont root1 root2 (MKDecl rest) (BPR p) pre rho ->
        MuBinCoCont root1 root2 (MKDecl ((hasEx, cs) : rest)) p pre rho
    MBCCFieldsNil :: MuBinCoCont root1 root2 (MKFields []) p pre rho
    MBCCFieldsCons ::
        MuBinCoCont root1 root2 (MKField c) (BPL p) pre rho ->
        MuBinCoCont root1 root2 (MKFields cs) (BPR p) pre rho ->
        MuBinCoCont root1 root2 (MKFields (c : cs)) p pre rho
    MBCCBaseNoEx ::
        (forall (e :: SExpr). (foreach (n :: Nat) -> BinAt root1 p (appendEnv pre (n : rho)) e) -> BinAt root2 p (appendEnv pre rho) e) ->
        MuBinCoCont root1 root2 (MKField MCBaseNoEx) p pre rho
    MBCCBaseEx ::
        ( forall (e :: SExpr).
          foreach (m0 :: Nat) ->
          BinAt root1 p (m0 : appendEnv pre (Zero : rho)) e ->
          (foreach (n :: Nat) -> ExBaseField (BinAt root1 p) (appendEnv pre (n : rho)) e) ->
          BinAt root2 p (m0 : appendEnv pre rho) e
        ) ->
        MuBinCoCont root1 root2 (MKField MCBaseEx) p pre rho
    MBCCSelf :: MuBinCoCont root1 root2 (MKField MCSelf) p pre rho
    MBCCList ::
        MuBinCoCont root1 root2 (MKField inner) p pre rho ->
        MuBinCoCont root1 root2 (MKField (MCList s inner)) p pre rho
    MBCCProd ::
        MuBinCoCont root1 root2 (MKField c1) (BPL p) pre rho ->
        MuBinCoCont root1 root2 (MKField c2) (BPR p) pre rho ->
        MuBinCoCont root1 root2 (MKField (MCProd c1 c2)) p pre rho
    MBCCArr ::
        (forall (e :: SExpr). BinAt root2 (BPL p) (appendEnv pre rho) e -> foreach (n :: Nat) -> BinAt root1 (BPL p) (appendEnv pre (n : rho)) e) ->
        MuBinCoCont root1 root2 (MKField c2) (BPR p) pre rho ->
        MuBinCoCont root1 root2 (MKField (MCArr c2)) p pre rho

-- | Project a constructor field-list co-continuity morphism from 'MuBinCoCont' along 'LookupPath'.
lookupMuBinCoCont ::
    LookupPath cons c base p (hasEx, cs) ->
    MuBinCoCont root1 root2 (MKDecl cons) base pre rho ->
    MuBinCoCont root1 root2 (MKFields cs) p pre rho
lookupMuBinCoCont LPHere (MBCCDeclCons relSub _) = relSub
lookupMuBinCoCont (LPThere l) (MBCCDeclCons _ relRest) = lookupMuBinCoCont l relRest

-- | Existential inductive field family packaged across varying @(kn, mn)@.
data ExMuField (root :: Bin (SizeEnv -> SExpr -> Type)) (d :: Nat) (cons :: List (Tuple2 Bool (List MuCode))) (p :: BinPath) (code :: MuCode) (rho :: SizeEnv) (e :: SExpr) where
    MkExMuField ::
        forall root d cons p code rho e.
        foreach (kn :: Nat) (mn :: Nat) ->
        InterpMu root d cons kn mn p code rho e ->
        ExMuField root d cons p code rho e

-- | Existential inductive field-list family packaged across varying @(kn, mn)@.
data ExMuFields (root :: Bin (SizeEnv -> SExpr -> Type)) (d :: Nat) (cons :: List (Tuple2 Bool (List MuCode))) (p :: BinPath) (codes :: List MuCode) (rho :: SizeEnv) (es :: List SExpr) where
    MkExMuFields ::
        forall root d cons p codes rho es.
        foreach (kn :: Nat) (mn :: Nat) ->
        InterpMuFields root d cons kn mn p codes rho es ->
        ExMuFields root d cons p codes rho es

-- | Helper existential wrapper for @SListValOrd (InterpMu ...) Infty@.
data ExSListMu (root :: Bin (SizeEnv -> SExpr -> Type)) (d :: Nat) (cons :: List (Tuple2 Bool (List MuCode))) (p :: BinPath) (inner :: MuCode) (rho :: SizeEnv) (e :: SExpr) where
    MkExSListMu ::
        forall root d cons p inner rho e.
        foreach (kn :: Nat) (mn :: Nat) ->
        SListValOrd (InterpMu root d cons kn mn p inner) Infty rho e ->
        ExSListMu root d cons p inner rho e

-- | Co-continuity of one inductive field at fixed height @k0@ and @m0@.
interpMuCoCont ::
    foreach (m0 :: Nat) (code :: MuCode) ->
    MuBinCoCont root1 root2 (MKDecl cons) BPHere pre rho ->
    MuBinCoCont root1 root2 (MKField code) p pre rho ->
    InterpMu root1 d cons k0 m0 p code (appendEnv pre (Zero : rho)) e ->
    (foreach (n :: Nat) -> ExMuField root1 d cons p code (appendEnv pre (n : rho)) e) ->
    InterpMu root2 d cons k0 m0 p code (appendEnv pre rho) e
interpMuCoCont _ MCBaseNoEx _ (MBCCBaseNoEx fn) (IMBaseNoEx _) fnAll =
    IMBaseNoEx (fn (\n -> case fnAll n of MkExMuField _ _ (IMBaseNoEx rn) -> rn))
interpMuCoCont m0 MCBaseEx _ (MBCCBaseEx fn) (IMBaseEx r0) fnAll =
    IMBaseEx (fn m0 r0 (\n -> case fnAll n of MkExMuField _ mn (IMBaseEx rn) -> MkExBaseField mn rn))
interpMuCoCont _ MCSelf rootRel MBCCSelf (IMSelf lt0 rec0) fnAll =
    IMSelf lt0 (muValFinCoCont rootRel rec0 (\n -> case fnAll n of MkExMuField _ mn (IMSelf _ recn) -> MuInfty mn recn))
interpMuCoCont m0 (MCList s inner) rootRel (MBCCList localRel) (IMList sl0) fnAll =
    case s of
        EInfty -> case sl0 of
            SLVInfty l0 slf0 ->
                IMList
                    ( SLVInfty
                        l0
                        ( slistInftyCoContMu
                            m0
                            inner
                            rootRel
                            localRel
                            slf0
                            (\n -> case fnAll n of MkExMuField kn mn (IMList sln) -> MkExSListMu kn mn sln)
                        )
                    )
        EFin sf -> case sf of
            Size0 -> case sl0 of
                SLVFin (SLVNil st) -> IMList (SLVFin (SLVNil st))
                SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
            SVar v -> case v of
                Zero -> case sl0 of
                    SLVFin slf0 ->
                        IMList
                            ( SLVFin
                                ( slistInftyCoContMu
                                    m0
                                    inner
                                    rootRel
                                    localRel
                                    slf0
                                    (\n -> case fnAll n of MkExMuField kn mn (IMList (SLVFin sln)) -> MkExSListMu kn mn (SLVInfty mn sln))
                                )
                            )
                Succ _ -> case sl0 of
                    SLVFin (SLVNil st) -> IMList (SLVFin (SLVNil st))
                    SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
            SizeUp _ -> case sl0 of
                SLVFin (SLVNil st) -> IMList (SLVFin (SLVNil st))
                SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
            SizeMax _ _ -> case sl0 of
                SLVFin (SLVNil st) -> IMList (SLVFin (SLVNil st))
                SLVFin (SLVCons _ _ _ lt _ _ _) -> case notLtZero lt of {}
interpMuCoCont m0 (MCProd c1 c2) rootRel (MBCCProd rl rr) (IMProd (MkRedProd ea eb st0 ra0 rb0)) fnAll =
    IMProd
        ( MkRedProd
            ea
            eb
            st0
            ( interpMuCoCont
                m0
                c1
                rootRel
                rl
                ra0
                ( \n -> case fnAll n of
                    MkExMuField kn mn (IMProd (MkRedProd _ _ stn ran _)) ->
                        case sStepsUniqueValue st0 SVPair stn SVPair of Refl -> MkExMuField kn mn ran
                )
            )
            ( interpMuCoCont
                m0
                c2
                rootRel
                rr
                rb0
                ( \n -> case fnAll n of
                    MkExMuField kn mn (IMProd (MkRedProd _ _ stn _ rbn)) ->
                        case sStepsUniqueValue st0 SVPair stn SVPair of Refl -> MkExMuField kn mn rbn
                )
            )
        )
interpMuCoCont m0 (MCArr c2) rootRel (MBCCArr fDom rCod) (IMArr norm fn0) fnAll =
    IMArr
        norm
        ( \x dx ->
            interpMuCoCont
                m0
                c2
                rootRel
                rCod
                (fn0 x (fDom dx Zero))
                (\n -> case fnAll n of MkExMuField kn mn (IMArr _ fnn) -> MkExMuField kn mn (fnn x (fDom dx n)))
        )

-- | Co-continuity of finite-skeleton sized lists inside 'IMList'.
slistInftyCoContMu ::
    foreach (m0 :: Nat) (inner :: MuCode) ->
    MuBinCoCont root1 root2 (MKDecl cons) BPHere pre rho ->
    MuBinCoCont root1 root2 (MKField inner) p pre rho ->
    SListValFin (InterpMu root1 d cons k0 m0 p inner) l0 (appendEnv pre (Zero : rho)) e ->
    (foreach (n :: Nat) -> ExSListMu root1 d cons p inner (appendEnv pre (n : rho)) e) ->
    SListValFin (InterpMu root2 d cons k0 m0 p inner) l0 (appendEnv pre rho) e
slistInftyCoContMu _ _ _ _ (SLVNil st) _ = SLVNil st
slistInftyCoContMu m0 inner rootRel localRel (SLVCons l' x xs lt0 st0 rx0 rxs0) fnAll =
    SLVCons
        l'
        x
        xs
        lt0
        st0
        ( interpMuCoCont
            m0
            inner
            rootRel
            localRel
            rx0
            ( \n -> case fnAll n of
                MkExSListMu kn mn (SLVInfty _ sln) -> case sln of
                    SLVNil stn -> case sStepsUniqueValue st0 SVCons stn SVNil of {}
                    SLVCons _ _ _ _ stn rxn _ -> case sStepsUniqueValue st0 SVCons stn SVCons of
                        Refl -> MkExMuField kn mn rxn
            )
        )
        ( slistInftyCoContMu
            m0
            inner
            rootRel
            localRel
            rxs0
            ( \n -> case fnAll n of
                MkExSListMu kn mn (SLVInfty _ sln) -> case sln of
                    SLVNil stn -> case sStepsUniqueValue st0 SVCons stn SVNil of {}
                    SLVCons l'' _ _ _ stn _ rxsn -> case sStepsUniqueValue st0 SVCons stn SVCons of
                        Refl -> MkExSListMu kn mn (SLVInfty l'' rxsn)
            )
        )

-- | Pointwise co-continuity of inductive field lists (both existential and non-existential).
interpMuFieldsCoCont ::
    foreach (m0 :: Nat) (codes :: List MuCode) ->
    MuBinCoCont root1 root2 (MKDecl cons) BPHere pre rho ->
    MuBinCoCont root1 root2 (MKFields codes) p pre rho ->
    InterpMuFields root1 d cons k0 m0 p codes (appendEnv pre (Zero : rho)) es ->
    (foreach (n :: Nat) -> ExMuFields root1 d cons p codes (appendEnv pre (n : rho)) es) ->
    InterpMuFields root2 d cons k0 m0 p codes (appendEnv pre rho) es
interpMuFieldsCoCont _ [] _ MBCCFieldsNil IMFsNil _ = IMFsNil
interpMuFieldsCoCont m0 (code : codes) rootRel (MBCCFieldsCons rf rfs) (IMFsCons x0 xs0) fnAll =
    IMFsCons
        (interpMuCoCont m0 code rootRel rf x0 (\n -> case fnAll n of MkExMuFields kn mn (IMFsCons xn _) -> MkExMuField kn mn xn))
        (interpMuFieldsCoCont m0 codes rootRel rfs xs0 (\n -> case fnAll n of MkExMuFields kn mn (IMFsCons _ xsn) -> MkExMuFields kn mn xsn))

-- | Co-continuity of finite-skeleton 'MuValFin' at fixed height @k0@.
muValFinCoCont ::
    MuBinCoCont root1 root2 (MKDecl cons) BPHere pre rho ->
    MuValFin root1 d cons k0 (appendEnv pre (Zero : rho)) e ->
    (foreach (n :: Nat) -> MuValOrd root1 d cons Infty (appendEnv pre (n : rho)) e) ->
    MuValFin root2 d cons k0 (appendEnv pre rho) e
muValFinCoCont rootRel (MkMuValFinNoEx c codes es lp0 st0 fs0) fnAll =
    MkMuValFinNoEx
        c
        codes
        es
        lp0
        st0
        ( interpMuFieldsCoCont
            Zero
            codes
            rootRel
            (lookupMuBinCoCont lp0 rootRel)
            fs0
            ( \n -> case fnAll n of
                MuInfty kn (MkMuValFinNoEx _ _ _ lpn stn fsn) ->
                    case sStepsUniqueValue st0 SVCon stn SVCon of
                        Refl -> case lookupPathUnique lp0 lpn of
                            (Refl, Refl) -> MkExMuFields kn Zero fsn
                MuInfty _ (MkMuValFinEx _ _ _ _ _ _ stn _) ->
                    case sStepsUniqueValue st0 SVCon stn SVCon of {}
            )
        )
muValFinCoCont rootRel (MkMuValFinEx c codes m0 es lp0 lt0 st0 fs0) fnAll =
    MkMuValFinEx
        c
        codes
        m0
        es
        lp0
        lt0
        st0
        ( interpMuFieldsCoCont
            m0
            codes
            rootRel
            (lookupMuBinCoCont lp0 rootRel)
            fs0
            ( \n -> case fnAll n of
                MuInfty _ (MkMuValFinNoEx _ _ _ _ stn _) ->
                    case sStepsUniqueValue st0 SVCon stn SVCon of {}
                MuInfty kn (MkMuValFinEx _ _ mn _ lpn _ stn fsn) ->
                    case sStepsUniqueValue st0 SVCon stn SVCon of
                        Refl -> case lookupPathUnique lp0 lpn of
                            (Refl, Refl) -> MkExMuFields kn mn fsn
            )
        )

-- | Co-continuity morphism tree for coinductive constructors parameterized by prefix @pre@ (uniform in @root1@, @root2@).
type NuBinCoCont :: Bin (SizeEnv -> SExpr -> Type) -> Bin (SizeEnv -> SExpr -> Type) -> NuBinKind -> BinPath -> SizeEnv -> SizeEnv -> Type
data NuBinCoCont root1 root2 k p pre rho where
    NBCCDeclNil :: NuBinCoCont root1 root2 (NKDecl []) p pre rho
    NBCCDeclCons ::
        NuBinCoCont root1 root2 (NKFields cs) (BPL p) pre rho ->
        NuBinCoCont root1 root2 (NKDecl rest) (BPR p) pre rho ->
        NuBinCoCont root1 root2 (NKDecl (cs : rest)) p pre rho
    NBCCFieldsNil :: NuBinCoCont root1 root2 (NKFields []) p pre rho
    NBCCFieldsCons ::
        NuBinCoCont root1 root2 (NKField c) (BPL p) pre rho ->
        NuBinCoCont root1 root2 (NKFields cs) (BPR p) pre rho ->
        NuBinCoCont root1 root2 (NKFields (c : cs)) p pre rho
    NBCCBase ::
        (forall (e :: SExpr). foreach (k :: Nat) -> (foreach (n :: Nat) -> BinAt root1 p (k : appendEnv pre (n : rho)) e) -> BinAt root2 p (k : appendEnv pre rho) e) ->
        NuBinCoCont root1 root2 (NKField NCBase) p pre rho
    NBCCDelaySelf :: NuBinCoCont root1 root2 (NKField NCDelaySelf) p pre rho
    NBCCDelayArr ::
        (forall (e :: SExpr). BinAt root2 p (appendEnv pre rho) e -> foreach (n :: Nat) -> BinAt root1 p (appendEnv pre (n : rho)) e) ->
        NuBinCoCont root1 root2 (NKField NCDelayArr) p pre rho

-- | Project a constructor field-list co-continuity morphism from 'NuBinCoCont' along 'LookupPath'.
lookupNuBinCoCont ::
    LookupPath cons c base p cs ->
    NuBinCoCont root1 root2 (NKDecl cons) base pre rho ->
    NuBinCoCont root1 root2 (NKFields cs) p pre rho
lookupNuBinCoCont LPHere (NBCCDeclCons relSub _) = relSub
lookupNuBinCoCont (LPThere l) (NBCCDeclCons _ relRest) = lookupNuBinCoCont l relRest

-- | Fuel-bounded co-continuity of 'InterpNu'.
interpNuCoCont ::
    foreach (fuel :: Nat) (m :: Nat) ->
    LE m fuel ->
    NuBinCoCont root1 root2 (NKDecl cons) BPHere pre rho ->
    NuBinCoCont root1 root2 (NKField code) p pre rho ->
    (foreach (n :: Nat) -> InterpNu root1 d cons m p code (appendEnv pre (n : rho)) e) ->
    InterpNu root2 d cons m p code (appendEnv pre rho) e
interpNuCoCont _ m _ _ (NBCCBase fn) fnAll =
    case fnAll Zero of
        INBase _ -> INBase (fn m (\n -> case fnAll n of INBase r -> r))
interpNuCoCont fuel _ leF rootRel NBCCDelaySelf fnAll =
    case fnAll Zero of
        INDelaySelf norm _ ->
            INDelaySelf
                norm
                ( \m' ltM ->
                    case fuel of
                        Zero -> case notLtZero (ltLeTrans ltM leF) of {}
                        Succ fuel' ->
                            nuValFinCoContBound
                                fuel'
                                m'
                                (ltSuccToLe (ltLeTrans ltM leF))
                                rootRel
                                (\n -> case fnAll n of INDelaySelf _ fnn -> fnn m' ltM)
                )
interpNuCoCont fuel _ leF rootRel (NBCCDelayArr fDom) fnAll =
    case fnAll Zero of
        INDelayArr norm _ ->
            INDelayArr
                norm
                ( \m' ltM ->
                    case fuel of
                        Zero -> case notLtZero (ltLeTrans ltM leF) of {}
                        Succ fuel' -> case fnAll Zero of
                            INDelayArr _ fn0 -> case fn0 m' ltM of
                                MkRedArr normF _ ->
                                    MkRedArr
                                        normF
                                        ( \x dx ->
                                            nuValFinCoContBound
                                                fuel'
                                                m'
                                                (ltSuccToLe (ltLeTrans ltM leF))
                                                rootRel
                                                ( \n -> case fnAll n of
                                                    INDelayArr _ fnn -> case fnn m' ltM of
                                                        MkRedArr _ fnArr -> fnArr x (fDom dx n)
                                                )
                                        )
                )

-- | Pointwise fuel-bounded co-continuity of 'InterpNuFields'.
interpNuFieldsCoCont ::
    foreach (fuel :: Nat) (m :: Nat) ->
    LE m fuel ->
    NuBinCoCont root1 root2 (NKDecl cons) BPHere pre rho ->
    NuBinCoCont root1 root2 (NKFields codes) p pre rho ->
    (foreach (n :: Nat) -> InterpNuFields root1 d cons m p codes (appendEnv pre (n : rho)) es) ->
    InterpNuFields root2 d cons m p codes (appendEnv pre rho) es
interpNuFieldsCoCont _ _ _ _ NBCCFieldsNil fnAll =
    case fnAll Zero of INFsNil -> INFsNil
interpNuFieldsCoCont fuel m leF rootRel (NBCCFieldsCons rf rfs) fnAll =
    case fnAll Zero of
        INFsCons _ _ ->
            INFsCons
                (interpNuCoCont fuel m leF rootRel rf (\n -> case fnAll n of INFsCons x _ -> x))
                (interpNuFieldsCoCont fuel m leF rootRel rfs (\n -> case fnAll n of INFsCons _ xs -> xs))

-- | Fuel-bounded co-continuity of 'NuValFin' at fixed @m@.
nuValFinCoContBound ::
    foreach (fuel :: Nat) (m :: Nat) ->
    LE m fuel ->
    NuBinCoCont root1 root2 (NKDecl cons) BPHere pre rho ->
    (foreach (n :: Nat) -> NuValFin root1 d cons m (appendEnv pre (n : rho)) e) ->
    NuValFin root2 d cons m (appendEnv pre rho) e
nuValFinCoContBound fuel m leF rootRel fnAll =
    case fnAll Zero of
        MkNuValFin c codes es lp0 st0 _ ->
            MkNuValFin
                c
                codes
                es
                lp0
                st0
                ( interpNuFieldsCoCont
                    fuel
                    m
                    leF
                    rootRel
                    (lookupNuBinCoCont lp0 rootRel)
                    ( \n -> case fnAll n of
                        MkNuValFin _ _ _ lpn stn fsn ->
                            case sStepsUniqueValue st0 SVCon stn SVCon of
                                Refl -> case lookupPathUnique lp0 lpn of
                                    (Refl, Refl) -> fsn
                    )
                )

-- | Co-continuity of 'NuValFin' at fixed @m@.
nuValFinCoCont ::
    foreach (m :: Nat) ->
    NuBinCoCont root1 root2 (NKDecl cons) BPHere pre rho ->
    (foreach (n :: Nat) -> NuValFin root1 d cons m (appendEnv pre (n : rho)) e) ->
    NuValFin root2 d cons m (appendEnv pre rho) e
nuValFinCoCont m rootRel fnAll = nuValFinCoContBound m m (leRefl m) rootRel fnAll

-- | Prefix-polymorphic co-continuity payload relation at prefix @pre@.
type PayloadCoCont :: SSig -> List STy -> List STy -> SizeEnv -> SizeEnv -> Type
data PayloadCoCont sig as1 as2 pre rho where
    PCCNil :: PayloadCoCont sig [] [] pre rho
    PCCCons ::
        ( forall (e :: SExpr).
          foreach (pre2 :: SizeEnv) ->
          (foreach (n :: Nat) -> Red0 sig (shiftSTySizeN (lenEnv pre2) a1) (appendEnv pre2 (appendEnv pre (n : rho))) e) ->
          Red0 sig (shiftSTySizeN (lenEnv pre2) a2) (appendEnv pre2 (appendEnv pre rho)) e
        ) ->
        PayloadCoCont sig as1 as2 pre rho ->
        PayloadCoCont sig (a1 : as1) (a2 : as2) pre rho

-- | Lift a plain co-continuity morphism on well-formed 'SL0' types to 'PayloadCoCont'.
mkPayloadCoContCons ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (a1 :: STy) (a2 :: STy) ->
    WfSTy sig Zero SL0 a1 ->
    WfSTy sig Zero SL0 a2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    (forall (e :: SExpr). (foreach (n :: Nat) -> Red0 sig a1 (appendEnv pre (n : rho)) e) -> Red0 sig a2 (appendEnv pre rho) e) ->
    PayloadCoCont sig as1 as2 pre rho ->
    PayloadCoCont sig (a1 : as1) (a2 : as2) pre rho
mkPayloadCoContCons sig ws a1 a2 wa1 wa2 pre rho f rest =
    PCCCons
        ( \pre2 fn ->
            red0ShiftNFwd
                sig
                ws
                a2
                wa2
                pre2
                (appendEnv pre rho)
                (f (\n -> red0ShiftNBwd sig ws a1 wa1 pre2 (appendEnv pre (n : rho)) (fn n)))
        )
        rest

-- | Length equality of 'PayloadCoCont'.
payloadCoContLen :: PayloadCoCont sig as1 as2 pre rho -> lenSTys as1 :~: lenSTys as2
payloadCoContLen PCCNil = Refl
payloadCoContLen (PCCCons _ rest) = case payloadCoContLen rest of Refl -> Refl

-- | Look up a payload entry from 'PayloadCoCont' at empty inner prefix.
lookupPayloadCoCont ::
    LTNat x arity ->
    lenSTys as1 :~: arity ->
    PayloadCoCont sig as1 as2 pre rho ->
    (foreach (n :: Nat) -> Red0 sig (instSTyParams Zero as1 (EFin Size0) (STVar x)) (appendEnv pre (n : rho)) e) ->
    Red0 sig (instSTyParams Zero as2 (EFin Size0) (STVar x)) (appendEnv pre rho) e
lookupPayloadCoCont (LESucc LEZero) Refl (PCCCons fn _) fnAll = fn [] fnAll
lookupPayloadCoCont (LESucc (LESucc lt)) Refl (PCCCons _ rest) fnAll = lookupPayloadCoCont (LESucc lt) Refl rest fnAll

-- | Look up a payload entry from 'PayloadCoCont' shifted under one outer size @k@.
lookupPayloadCoCont1 ::
    foreach (as1 :: List STy) (as2 :: List STy) (pre :: SizeEnv) (rho :: SizeEnv) ->
    LTNat x arity ->
    lenSTys as1 :~: arity ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (k :: Nat) ->
    (foreach (n :: Nat) -> Red0 sig (SubstPayloadUnder1 as1 (STVar x)) (k : appendEnv pre (n : rho)) e) ->
    Red0 sig (SubstPayloadUnder1 as2 (STVar x)) (k : appendEnv pre rho) e
lookupPayloadCoCont1 (_ : _) (_ : _) _ _ (LESucc LEZero) Refl (PCCCons fn _) k fnAll = fn [k] fnAll
lookupPayloadCoCont1 (_ : as1) (_ : as2) pre rho (LESucc (LESucc lt)) Refl (PCCCons _ rest) k fnAll =
    lookupPayloadCoCont1 as1 as2 pre rho (LESucc lt) Refl rest k fnAll

-- | Co-continuity of depth-0 'PosSTy' across 'PayloadCoCont'.
posCoCont0 ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (f :: STy) ->
    PosSTy sig d Zero arity f ->
    (foreach (n :: Nat) -> Red0 sig (instSTyParams Zero as1 (EFin Size0) f) (appendEnv pre (n : rho)) e) ->
    Red0 sig (instSTyParams Zero as2 (EFin Size0) f) (appendEnv pre rho) e
posCoCont0 _ _ _ _ _ _ _ eqLen _ _ _ _ pcc (STVar _) (PSTVar lt) fnAll = lookupPayloadCoCont lt eqLen pcc fnAll
posCoCont0 _ _ _ _ _ _ _ _ _ _ _ _ _ STUnit PSTUnit fnAll = redUnitCast (fnAll Zero)
posCoCont0 _ _ _ _ _ _ _ _ _ _ _ _ _ STBool PSTBool fnAll = redBoolCast (fnAll Zero)
posCoCont0 _ _ _ _ _ _ _ _ _ _ _ _ _ STNat PSTNat fnAll = redNatCast (fnAll Zero)
posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (STProd a b) (PSTProd pa pb) fnAll =
    elimRedProd
        (fnAll Zero)
        ( \ea eb st0 _ _ ->
            MkRedProd
                ea
                eb
                st0
                (posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc a pa (\n -> projRedProdFst st0 (fnAll n)))
                (posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc b pb (\n -> projRedProdSnd st0 (fnAll n)))
        )
posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (STArr a b) (PSTArr pa pb) fnAll =
    case posZeroNoArgs Zero as1 (EFin Size0) pa of
        Refl -> case posZeroNoArgs Zero as2 (EFin Size0) pa of
            Refl -> case fnAll Zero of
                MkRedArr norm _ ->
                    MkRedArr
                        norm
                        ( \x rx ->
                            posCoCont0
                                sig
                                ws
                                bound
                                d
                                leD
                                as1
                                as2
                                eqLen
                                was1
                                was2
                                pre
                                rho
                                pcc
                                b
                                pb
                                (\n -> case fnAll n of MkRedArr _ fnn -> fnn x (posZeroEnvIndep sig ws bound d leD a pa (appendEnv pre rho) (appendEnv pre (n : rho)) rx))
                        )
posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (STList s a) (PSTList fs pa) fnAll =
    case fs of
        FSZero -> case fnAll Zero of
            MkSListVal (SLVFin (SLVNil st)) -> MkSListVal (SLVFin (SLVNil st))
            MkSListVal (SLVFin (SLVCons _ _ _ lt _ _ _)) -> case notLtZero lt of {}
        FSInfty -> case fnAll Zero of
            MkSListVal (SLVInfty k0 sl0) ->
                MkSListVal
                    ( SLVInfty
                        k0
                        ( slistInftyCoCont
                            pre
                            rho
                            (\fn -> posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc a pa fn)
                            sl0
                            (\n -> case fnAll n of MkSListVal sln -> sln)
                        )
                    )
        FSVar lt -> case notLtZero lt of {}
posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (STMu d' s xs) (PSTMu lt ld fs eqL pxs) fnAll =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysParamsZero Zero as1 (EFin Size0) pxs of
                    Refl -> case payloadCoContLen pcc of
                        Refl ->
                            let xs1 = instSTysParams Zero as1 (EFin Size0) xs
                                xs2 = instSTysParams Zero as2 (EFin Size0) xs
                                wxs1 = wfInstPosSTys Zero as1 (EFin Size0) eqLen was1 pxs
                                wxs2 = wfInstPosSTys Zero as2 (EFin Size0) eqLen was2 pxs
                                pccXs = posCoCont0List sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc xs pxs
                                rel = muDeclCoCont sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 xs2 eqL wxs1 wxs2 pre rho pccXs (lookupDeclCons sig d') wfCons
                             in case fs of
                                    FSZero -> case fnAll Zero of
                                        MkMuVal (MuFin mv0) ->
                                            MkMuVal (MuFin (muValFinCoCont rel mv0 (\n -> case fnAll n of MkMuVal (MuFin mvn) -> MuInfty Zero mvn)))
                                    FSInfty -> case fnAll Zero of
                                        MkMuVal (MuInfty k0 mv0) ->
                                            MkMuVal (MuInfty k0 (muValFinCoCont rel mv0 (\n -> case fnAll n of MkMuVal mvn -> mvn)))
                                    FSVar lt0 -> case notLtZero lt0 of {}
posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (STNu d' s xs) (PSTNu lt ld fs eqL pxs) fnAll =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysParamsZero Zero as1 (EFin Size0) pxs of
                    Refl -> case payloadCoContLen pcc of
                        Refl ->
                            let xs1 = instSTysParams Zero as1 (EFin Size0) xs
                                xs2 = instSTysParams Zero as2 (EFin Size0) xs
                                wxs1 = wfInstPosSTys Zero as1 (EFin Size0) eqLen was1 pxs
                                wxs2 = wfInstPosSTys Zero as2 (EFin Size0) eqLen was2 pxs
                                pccXs = posCoCont0List sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc xs pxs
                                rel = nuDeclCoCont sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 xs2 eqL wxs1 wxs2 pre rho pccXs (lookupDeclCons sig d') wfCons
                             in case fs of
                                    FSZero -> MkNuVal (NuFin (nuValFinCoCont Zero rel (\n -> case fnAll n of MkNuVal (NuFin nv) -> nv)))
                                    FSInfty -> MkNuVal (NuInfty (\m -> nuValFinCoCont m rel (\n -> case fnAll n of MkNuVal (NuInfty fn) -> fn m)))
                                    FSVar lt0 -> case notLtZero lt0 of {}

-- | Pointwise 'posCoCont0' building 'PayloadCoCont'.
posCoCont0List ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (xs :: List STy) ->
    PosSTys sig d Zero arity xs ->
    PayloadCoCont sig (instSTysParams Zero as1 (EFin Size0) xs) (instSTysParams Zero as2 (EFin Size0) xs) pre rho
posCoCont0List _ _ _ _ _ _ _ _ _ _ _ _ _ [] PSTsNil = PCCNil
posCoCont0List sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (x : xs) (PSTsCons px pxs) =
    let wx1 = wfInstPosSTy Zero as1 (EFin Size0) eqLen was1 px
        wx2 = wfInstPosSTy Zero as2 (EFin Size0) (case payloadCoContLen pcc of Refl -> eqLen) was2 px
     in mkPayloadCoContCons
            sig
            ws
            (instSTyParams Zero as1 (EFin Size0) x)
            (instSTyParams Zero as2 (EFin Size0) x)
            wx1
            wx2
            pre
            rho
            (\fn -> posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc x px fn)
            (posCoCont0List sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc xs pxs)

-- | Co-continuity of depth-1 'PosSTy' at fixed outer size @k@ across 'PayloadCoCont'.
posCoCont1 ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (k :: Nat) (f :: STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    (foreach (n :: Nat) -> Red0 sig (SubstPayloadUnder1 as1 f) (k : appendEnv pre (n : rho)) e) ->
    Red0 sig (SubstPayloadUnder1 as2 f) (k : appendEnv pre rho) e
posCoCont1 _ _ _ _ _ as1 as2 eqLen _ _ pre rho pcc k (STVar _) (PSTVar lt) fnAll =
    lookupPayloadCoCont1 as1 as2 pre rho lt eqLen pcc k fnAll
posCoCont1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ STUnit PSTUnit fnAll = redUnitCast (fnAll Zero)
posCoCont1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ STBool PSTBool fnAll = redBoolCast (fnAll Zero)
posCoCont1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ STNat PSTNat fnAll = redNatCast (fnAll Zero)
posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k (STProd a b) (PSTProd pa pb) fnAll =
    elimRedProd
        (fnAll Zero)
        ( \ea eb st0 _ _ ->
            MkRedProd
                ea
                eb
                st0
                (posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k a pa (\n -> projRedProdFst st0 (fnAll n)))
                (posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k b pb (\n -> projRedProdSnd st0 (fnAll n)))
        )
posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k (STArr a b) (PSTArr pa pb) fnAll =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) pa of
            Refl -> case fnAll Zero of
                MkRedArr norm _ ->
                    MkRedArr
                        norm
                        ( \x rx ->
                            posCoCont1
                                sig
                                ws
                                bound
                                d
                                leD
                                as1
                                as2
                                eqLen
                                was1
                                was2
                                pre
                                rho
                                pcc
                                k
                                b
                                pb
                                (\n -> case fnAll n of MkRedArr _ fnn -> fnn x (posZeroEnvIndep sig ws bound d leD a pa (k : appendEnv pre rho) (k : appendEnv pre (n : rho)) rx))
                        )
posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k (STList s a) (PSTList fs pa) fnAll =
    case fs of
        FSZero -> case fnAll Zero of
            MkSListVal (SLVFin (SLVNil st)) -> MkSListVal (SLVFin (SLVNil st))
            MkSListVal (SLVFin (SLVCons _ _ _ lt _ _ _)) -> case notLtZero lt of {}
        FSInfty -> case fnAll Zero of
            MkSListVal (SLVInfty l0 sl0) ->
                MkSListVal
                    ( SLVInfty
                        l0
                        ( slistInftyCoCont
                            (k : pre)
                            rho
                            (\fn -> posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k a pa fn)
                            sl0
                            (\n -> case fnAll n of MkSListVal sln -> sln)
                        )
                    )
        FSVar (LESucc LEZero) -> case fnAll Zero of
            MkSListVal (SLVFin sl0) ->
                MkSListVal
                    ( SLVFin
                        ( slistInftyCoCont
                            (k : pre)
                            rho
                            (\fn -> posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k a pa fn)
                            sl0
                            (\n -> case fnAll n of MkSListVal (SLVFin sln) -> SLVInfty k sln)
                        )
                    )
posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k (STMu d' s xs) (PSTMu lt ld fs eqL pxs) fnAll =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) pxs of
                    Refl -> case lenShiftSTysSizeRaw Zero as1 of
                        Refl -> case lenShiftSTysSizeRaw Zero as2 of
                            Refl -> case payloadCoContLen pcc of
                                Refl ->
                                    let xs1 = instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs
                                        xs2 = instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs
                                        wxs1 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) eqLen (wfShiftSTysSize Zero was1) pxs
                                        wxs2 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) eqLen (wfShiftSTysSize Zero was2) pxs
                                        pccXs = posCoCont1List sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k xs pxs
                                        rel = muDeclCoCont sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 xs2 eqL wxs1 wxs2 (k : pre) rho pccXs (lookupDeclCons sig d') wfCons
                                     in case fs of
                                            FSZero -> case fnAll Zero of
                                                MkMuVal (MuFin mv0) ->
                                                    MkMuVal (MuFin (muValFinCoCont rel mv0 (\n -> case fnAll n of MkMuVal (MuFin mvn) -> MuInfty Zero mvn)))
                                            FSInfty -> case fnAll Zero of
                                                MkMuVal (MuInfty l0 mv0) ->
                                                    MkMuVal (MuInfty l0 (muValFinCoCont rel mv0 (\n -> case fnAll n of MkMuVal mvn -> mvn)))
                                            FSVar (LESucc LEZero) -> case fnAll Zero of
                                                MkMuVal (MuFin mv0) ->
                                                    MkMuVal (MuFin (muValFinCoCont rel mv0 (\n -> case fnAll n of MkMuVal (MuFin mvn) -> MuInfty k mvn)))
posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k (STNu d' s xs) (PSTNu lt ld fs eqL pxs) fnAll =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) pxs of
                    Refl -> case lenShiftSTysSizeRaw Zero as1 of
                        Refl -> case lenShiftSTysSizeRaw Zero as2 of
                            Refl -> case payloadCoContLen pcc of
                                Refl ->
                                    let xs1 = instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs
                                        xs2 = instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs
                                        wxs1 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) eqLen (wfShiftSTysSize Zero was1) pxs
                                        wxs2 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) eqLen (wfShiftSTysSize Zero was2) pxs
                                        pccXs = posCoCont1List sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k xs pxs
                                        rel = nuDeclCoCont sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 xs2 eqL wxs1 wxs2 (k : pre) rho pccXs (lookupDeclCons sig d') wfCons
                                     in case fs of
                                            FSZero -> MkNuVal (NuFin (nuValFinCoCont Zero rel (\n -> case fnAll n of MkNuVal (NuFin nv) -> nv)))
                                            FSInfty -> MkNuVal (NuInfty (\m -> nuValFinCoCont m rel (\n -> case fnAll n of MkNuVal (NuInfty fn) -> fn m)))
                                            FSVar (LESucc LEZero) -> MkNuVal (NuFin (nuValFinCoCont k rel (\n -> case fnAll n of MkNuVal (NuFin nv) -> nv)))

-- | Pointwise 'posCoCont1' building 'PayloadCoCont' at prefix @k : pre@.
posCoCont1List ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (k :: Nat) (xs :: List STy) ->
    PosSTys sig d (Succ Zero) arity xs ->
    PayloadCoCont
        sig
        (instSTysParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) xs)
        (instSTysParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) xs)
        (k : pre)
        rho
posCoCont1List _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] PSTsNil = PCCNil
posCoCont1List sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k (x : xs) (PSTsCons px pxs) =
    let wx1 = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) (case lenShiftSTysSizeRaw Zero as1 of Refl -> eqLen) (wfShiftSTysSize Zero was1) px
        wx2 = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) (case lenShiftSTysSizeRaw Zero as2 of Refl -> case payloadCoContLen pcc of Refl -> eqLen) (wfShiftSTysSize Zero was2) px
     in mkPayloadCoContCons
            sig
            ws
            (instSTyParams (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) x)
            (instSTyParams (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) x)
            wx1
            wx2
            (k : pre)
            rho
            (\fn -> posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k x px fn)
            (posCoCont1List sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k xs pxs)

-- | Co-continuity of a non-recursive existential inductive field at fixed @m0@.
muFieldNonRecCoCont ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (m0 :: Nat) (f :: STy) ->
    MuFieldOk sig d arity True f ->
    mentionsDecl d f :~: False ->
    (foreach (n :: Nat) -> Red0 sig (SubstPayloadUnder1 as1 f) (m0 : appendEnv pre (n : rho)) e) ->
    Red0 sig (SubstPayloadUnder1 as2 f) (m0 : appendEnv pre rho) e
muFieldNonRecCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 f (MFBaseEx _ pf) _ fnAll =
    posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 f pf fnAll
muFieldNonRecCoCont _ _ _ d _ _ _ _ _ _ _ _ _ _ _ MFSelf eqFalse _ =
    case eqNatRefl d of Refl -> case eqFalse of {}
muFieldNonRecCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 (STList s inner) (MFListSelf fs pin) eqFalse fnAll =
    case fs of
        FSZero -> case fnAll Zero of
            MkSListVal (SLVFin (SLVNil st)) -> MkSListVal (SLVFin (SLVNil st))
            MkSListVal (SLVFin (SLVCons _ _ _ lt _ _ _)) -> case notLtZero lt of {}
        FSInfty -> case fnAll Zero of
            MkSListVal (SLVInfty l0 sl0) ->
                MkSListVal
                    ( SLVInfty
                        l0
                        ( slistInftyCoCont
                            (m0 : pre)
                            rho
                            (\fn -> muFieldNonRecCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 inner pin eqFalse fn)
                            sl0
                            (\n -> case fnAll n of MkSListVal sln -> sln)
                        )
                    )
        FSVar (LESucc LEZero) -> case fnAll Zero of
            MkSListVal (SLVFin sl0) ->
                MkSListVal
                    ( SLVFin
                        ( slistInftyCoCont
                            (m0 : pre)
                            rho
                            (\fn -> muFieldNonRecCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 inner pin eqFalse fn)
                            sl0
                            (\n -> case fnAll n of MkSListVal (SLVFin sln) -> SLVInfty m0 sln)
                        )
                    )
muFieldNonRecCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 (STProd a b) (MFProd pa pb) eqFalse fnAll =
    case orBoolFalseL (mentionsDecl d a) (mentionsDecl d b) eqFalse of
        (eqA, eqB) ->
            elimRedProd
                (fnAll Zero)
                ( \ea eb st0 _ _ ->
                    MkRedProd
                        ea
                        eb
                        st0
                        (muFieldNonRecCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 a pa eqA (\n -> projRedProdFst st0 (fnAll n)))
                        (muFieldNonRecCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 b pb eqB (\n -> projRedProdSnd st0 (fnAll n)))
                )
muFieldNonRecCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc m0 (STArr a b) (MFArr pa pb) eqFalse fnAll =
    case posNoSelf pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as1) (EFin Size0) pa of
            Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero as2) (EFin Size0) pa of
                Refl -> case fnAll Zero of
                    MkRedArr norm _ ->
                        MkRedArr
                            norm
                            ( \x rx ->
                                muFieldNonRecCoCont
                                    sig
                                    ws
                                    bound
                                    d
                                    leD
                                    as1
                                    as2
                                    eqLen
                                    was1
                                    was2
                                    pre
                                    rho
                                    pcc
                                    m0
                                    b
                                    pb
                                    eqFalse
                                    (\n -> case fnAll n of MkRedArr _ fnn -> fnn x (posZeroEnvIndep sig ws bound d leD a pa (m0 : appendEnv pre rho) (m0 : appendEnv pre (n : rho)) rx))
                            )

-- | Build 'MuBinCoCont' for all constructors of an inductive declaration @d@ at root 'BPHere'.
muDeclCoCont ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig InductiveDecl d arity cons ->
    MuBinCoCont (Red0Bin sig (muConsTree d as1 cons)) (Red0Bin sig (muConsTree d as2 cons)) (MKDecl (muConsCodes d cons)) BPHere pre rho
muDeclCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc cons wfCons =
    muDeclCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc cons wfCons Refl Refl

-- | Path-parameterized builder for 'muDeclCoCont'.
muDeclCoContAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig InductiveDecl d arity cons ->
    BinSub root1 p :~: Red0Bin sig (muConsTree d as1 cons) ->
    BinSub root2 p :~: Red0Bin sig (muConsTree d as2 cons) ->
    MuBinCoCont root1 root2 (MKDecl (muConsCodes d cons)) p pre rho
muDeclCoContAt _ _ _ _ _ _ _ _ _ _ _ _ _ [] WfSConsNil _ _ = MBCCDeclNil
muDeclCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (MkSCon hasEx fs : cons) (WfSConsCons (WfSMuCon mfs) rest) Refl Refl =
    MBCCDeclCons
        (muFieldsCoContAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc hasEx fs mfs Refl Refl)
        (muDeclCoContAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc cons rest Refl Refl)

-- | Build 'MuBinCoCont' for one inductive constructor's fields at path @p@.
muFieldsCoContAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (hasEx :: Bool) (fs :: List STy) ->
    MuFieldsOk sig d arity hasEx fs ->
    BinSub root1 p :~: Red0Bin sig (muFieldsTree d hasEx as1 fs) ->
    BinSub root2 p :~: Red0Bin sig (muFieldsTree d hasEx as2 fs) ->
    MuBinCoCont root1 root2 (MKFields (muFieldsCodes d hasEx fs)) p pre rho
muFieldsCoContAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] MFsNil _ _ = MBCCFieldsNil
muFieldsCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc hasEx (f : fs) (MFsCons mf mfs) Refl Refl =
    MBCCFieldsCons
        (muFieldCoContAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc hasEx f mf Refl Refl)
        (muFieldsCoContAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc hasEx fs mfs Refl Refl)

-- | Build 'MuBinCoCont' for one inductive field at path @p@ (using 'muFieldNonRecTransfer' to normalize existential sizes to @m0@).
muFieldCoContAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (hasEx :: Bool) (f :: STy) ->
    MuFieldOk sig d arity hasEx f ->
    BinSub root1 p :~: Red0Bin sig (muFieldTree d hasEx as1 f) ->
    BinSub root2 p :~: Red0Bin sig (muFieldTree d hasEx as2 f) ->
    MuBinCoCont root1 root2 (MKField (muFieldCode d hasEx f)) p pre rho

-- | Recursive branch of 'muFieldCoContAt' when @mentionsDecl d f :~: True@.
muFieldCoContTrueAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (f :: STy) ->
    MuFieldOk sig d arity True f ->
    mentionsDecl d f :~: True ->
    BinSub root1 p :~: Red0Bin sig (muFieldTreeIf True d as1 f) ->
    BinSub root2 p :~: Red0Bin sig (muFieldTreeIf True d as2 f) ->
    MuBinCoCont root1 root2 (MKField (muFieldCodeIf True d f)) p pre rho
muFieldCoContTrueAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (MFBaseEx _ pf) eqTrue _ _ =
    case posNoSelf pf of Refl -> case eqTrue of {}
muFieldCoContTrueAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ MFSelf _ _ _ = MBCCSelf
muFieldCoContTrueAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (STList _ inner) (MFListSelf _ pin) _ Refl Refl =
    MBCCList (muFieldCoContAt @root1 @root2 @p sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc True inner pin Refl Refl)
muFieldCoContTrueAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (STProd x y) (MFProd pa pb) _ Refl Refl =
    MBCCProd
        (muFieldCoContAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc True x pa Refl Refl)
        (muFieldCoContAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc True y pb Refl Refl)
muFieldCoContTrueAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (STArr x y) (MFArr pa pb) _ Refl Refl =
    MBCCArr
        (\rx n -> posZeroEnvIndep sig ws bound d leD x pa (appendEnv pre rho) (appendEnv pre (n : rho)) rx)
        (muFieldCoContAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc True y pb Refl Refl)

muFieldCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc False f (MFBase pf) Refl Refl =
    MBCCBaseNoEx (\fn -> posCoCont0 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc f pf (\n -> fn n))
muFieldCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc True f mf eq1 eq2 =
    inspectBool
        (mentionsDecl d f)
        ( \eqFalse -> case eqFalse of
            Refl -> case eq1 of
                Refl -> case eq2 of
                    Refl ->
                        MBCCBaseEx
                            ( \m0 r0 fnAll ->
                                muFieldNonRecCoCont
                                    sig
                                    ws
                                    bound
                                    d
                                    leD
                                    as1
                                    as2
                                    eqLen
                                    was1
                                    was2
                                    pre
                                    rho
                                    pcc
                                    m0
                                    f
                                    mf
                                    eqFalse
                                    ( \n -> case fnAll n of
                                        MkExBaseField mn rn ->
                                            muFieldNonRecTransfer
                                                sig
                                                ws
                                                bound
                                                d
                                                leD
                                                as1
                                                eqLen
                                                was1
                                                (appendEnv pre (Zero : rho))
                                                (appendEnv pre (n : rho))
                                                (appendEnv pre (n : rho))
                                                (payloadTransferSnd as1)
                                                m0
                                                mn
                                                f
                                                mf
                                                eqFalse
                                                r0
                                                rn
                                    )
                            )
        )
        ( \eqTrue -> case eqTrue of
            Refl -> muFieldCoContTrueAt @root1 @root2 @p sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc f mf eqTrue eq1 eq2
        )

-- | Build 'NuBinCoCont' for all constructors of a coinductive declaration @d@ at root 'BPHere'.
nuDeclCoCont ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    NuBinCoCont (Red0Bin sig (nuConsTree as1 cons)) (Red0Bin sig (nuConsTree as2 cons)) (NKDecl (nuConsCodes cons)) BPHere pre rho
nuDeclCoCont sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc cons wfCons =
    nuDeclCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc cons wfCons Refl Refl

-- | Path-parameterized builder for 'nuDeclCoCont'.
nuDeclCoContAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    BinSub root1 p :~: Red0Bin sig (nuConsTree as1 cons) ->
    BinSub root2 p :~: Red0Bin sig (nuConsTree as2 cons) ->
    NuBinCoCont root1 root2 (NKDecl (nuConsCodes cons)) p pre rho
nuDeclCoContAt _ _ _ _ _ _ _ _ _ _ _ _ _ [] WfSConsNil _ _ = NBCCDeclNil
nuDeclCoContAt _ _ _ _ _ _ _ _ _ _ _ _ _ (MkSCon True _ : _) (WfSConsCons wfc _) _ _ = case wfc of {}
nuDeclCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (MkSCon False fs : cons) (WfSConsCons (WfSNuCon nfs) rest) Refl Refl =
    NBCCDeclCons
        (nuFieldsCoContAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc fs nfs Refl Refl)
        (nuDeclCoContAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc cons rest Refl Refl)

-- | Build 'NuBinCoCont' for one coinductive constructor's fields at path @p@.
nuFieldsCoContAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (fs :: List STy) ->
    NuFieldsOk sig d arity fs ->
    BinSub root1 p :~: Red0Bin sig (nuFieldsTree as1 fs) ->
    BinSub root2 p :~: Red0Bin sig (nuFieldsTree as2 fs) ->
    NuBinCoCont root1 root2 (NKFields (nuFieldsCodes fs)) p pre rho
nuFieldsCoContAt _ _ _ _ _ _ _ _ _ _ _ _ _ [] NFsNil _ _ = NBCCFieldsNil
nuFieldsCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc (f : fs) (NFsCons nf nfs) Refl Refl =
    NBCCFieldsCons
        (nuFieldCoContAt @root1 @root2 @(BPL p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc f nf Refl Refl)
        (nuFieldsCoContAt @root1 @root2 @(BPR p) sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc fs nfs Refl Refl)

-- | Build 'NuBinCoCont' for one coinductive field at path @p@.
nuFieldCoContAt ::
    forall root1 root2 p arity.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (as1 :: List STy) (as2 :: List STy) ->
    lenSTys as1 :~: arity ->
    WfSTys sig Zero as1 ->
    WfSTys sig Zero as2 ->
    foreach (pre :: SizeEnv) (rho :: SizeEnv) ->
    PayloadCoCont sig as1 as2 pre rho ->
    foreach (f :: STy) ->
    NuFieldOk sig d arity f ->
    BinSub root1 p :~: Red0Bin sig (nuFieldTree as1 f) ->
    BinSub root2 p :~: Red0Bin sig (nuFieldTree as2 f) ->
    NuBinCoCont root1 root2 (NKField (nuFieldCode f)) p pre rho
nuFieldCoContAt sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc f (NFBase _ pf) eq1 eq2 =
    case posNoDelayed @as1 pf of
        Refl -> case posNoDelayed @as2 pf of
            Refl -> case posNoDelayedCode pf of
                Refl -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> NBCCBase (\k fnAll -> posCoCont1 sig ws bound d leD as1 as2 eqLen was1 was2 pre rho pcc k f pf (\n -> fnAll n))
nuFieldCoContAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ NFDelaySelf _ _ = NBCCDelaySelf
nuFieldCoContAt sig ws bound d leD _ _ _ _ _ pre rho _ (STDelayed _ (STArr a _)) (NFDelayArr pa) Refl Refl =
    NBCCDelayArr (\rx n -> posZeroEnvIndep sig ws bound d leD a pa (appendEnv pre rho) (appendEnv pre (n : rho)) rx)

-- | Abel (LMCS 2008) co-continuity of contravariant 'PosSTy' at @EInfty@ (for 'STyCaseNu' at @EInfty@).
posContraToInfty ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (f :: STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    isContravariant (sizePolOf Zero f) :~: True ->
    foreach (rho :: SizeEnv) ->
    (foreach (n :: Nat) -> Red0 sig (SubstPayloadUnder1 args f) (n : rho) e) ->
    Red0 sig (instSTyParams Zero args EInfty f) rho e
posContraToInfty sig ws _ _ _ args eqLen was (STVar x) (PSTVar lt) _ rho fnAll =
    case nthShiftSTysSize Zero args lt eqLen of
        Refl -> red0ShiftBwd sig ws (nthSTy args x) (wfNthSTy lt eqLen was) Zero Zero rho (fnAll Zero)
posContraToInfty _ _ _ _ _ _ _ _ STUnit PSTUnit _ _ fnAll = redUnitCast (fnAll Zero)
posContraToInfty _ _ _ _ _ _ _ _ STBool PSTBool _ _ fnAll = redBoolCast (fnAll Zero)
posContraToInfty _ _ _ _ _ _ _ _ STNat PSTNat _ _ fnAll = redNatCast (fnAll Zero)
posContraToInfty sig ws bound d leD args eqLen was (STProd a b) (PSTProd pa pb) eqC rho fnAll =
    case isContraJoin (sizePolOf Zero a) (sizePolOf Zero b) eqC of
        (eqA, eqB) ->
            elimRedProd
                (fnAll Zero)
                ( \ea eb st0 _ _ ->
                    MkRedProd
                        ea
                        eb
                        st0
                        (posContraToInfty sig ws bound d leD args eqLen was a pa eqA rho (\n -> projRedProdFst st0 (fnAll n)))
                        (posContraToInfty sig ws bound d leD args eqLen was b pb eqB rho (\n -> projRedProdSnd st0 (fnAll n)))
                )
posContraToInfty sig ws bound d leD args eqLen was (STArr a b) (PSTArr pa pb) eqC rho fnAll =
    case posZeroNoArgs Zero args EInfty pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
            Refl -> case posZeroPolIrr Zero pa of
                Refl -> case fnAll Zero of
                    MkRedArr norm _ ->
                        MkRedArr
                            norm
                            ( \x rx ->
                                posContraToInfty
                                    sig
                                    ws
                                    bound
                                    d
                                    leD
                                    args
                                    eqLen
                                    was
                                    b
                                    pb
                                    eqC
                                    rho
                                    (\n -> case fnAll n of MkRedArr _ fnn -> fnn x (posZeroEnvIndep sig ws bound d leD a pa rho (n : rho) rx))
                            )
posContraToInfty sig ws bound d leD args eqLen was (STList s a) (PSTList fs pa) eqC rho fnAll =
    case fs of
        FSZero -> case fnAll Zero of
            MkSListVal (SLVFin (SLVNil st)) -> MkSListVal (SLVFin (SLVNil st))
            MkSListVal (SLVFin (SLVCons _ _ _ lt _ _ _)) -> case notLtZero lt of {}
        FSInfty -> case fnAll Zero of
            MkSListVal (SLVInfty k0 sl0) ->
                MkSListVal
                    ( SLVInfty
                        k0
                        ( slistInftyCoCont
                            []
                            rho
                            (\fn -> posContraToInfty sig ws bound d leD args eqLen was a pa eqC rho fn)
                            sl0
                            (\n -> case fnAll n of MkSListVal sln -> sln)
                        )
                    )
        FSVar (LESucc LEZero) -> case isContraJoin Pos (sizePolOf Zero a) eqC of
            (bad, _) -> case bad of {}
posContraToInfty sig ws bound d leD args eqLen was (STMu d' s xs) (PSTMu lt ld fs eqL pxs) eqC rho fnAll =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case fs of
            FSZero -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero args of
                            Refl -> case fnAll Zero of
                                MkMuVal (MuFin mv0) ->
                                    MkMuVal
                                        ( MuFin
                                            ( muValFinCoCont
                                                ( muDeclCoCont
                                                    sig
                                                    ws
                                                    bound'
                                                    d'
                                                    (ltSuccToLe (ltLeTrans lt leD))
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                    (instSTysParams Zero args EInfty xs)
                                                    eqL
                                                    (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                    (wfInstPosSTys Zero args EInfty eqLen was pxs)
                                                    []
                                                    rho
                                                    (posContraToInftyList sig ws bound d leD args eqLen was xs pxs eqC rho)
                                                    (lookupDeclCons sig d')
                                                    wfCons
                                                )
                                                mv0
                                                (\n -> case fnAll n of MkMuVal (MuFin mvn) -> MuInfty Zero mvn)
                                            )
                                        )
            FSInfty -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero args of
                            Refl -> case fnAll Zero of
                                MkMuVal (MuInfty k0 mv0) ->
                                    MkMuVal
                                        ( MuInfty
                                            k0
                                            ( muValFinCoCont
                                                ( muDeclCoCont
                                                    sig
                                                    ws
                                                    bound'
                                                    d'
                                                    (ltSuccToLe (ltLeTrans lt leD))
                                                    (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
                                                    (instSTysParams Zero args EInfty xs)
                                                    eqL
                                                    (wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs)
                                                    (wfInstPosSTys Zero args EInfty eqLen was pxs)
                                                    []
                                                    rho
                                                    (posContraToInftyList sig ws bound d leD args eqLen was xs pxs eqC rho)
                                                    (lookupDeclCons sig d')
                                                    wfCons
                                                )
                                                mv0
                                                (\n -> case fnAll n of MkMuVal mvn -> mvn)
                                            )
                                        )
            FSVar (LESucc LEZero) -> case isContraJoin Pos (sizePolOfList Zero xs) eqC of
                (bad, _) -> case bad of {}
posContraToInfty sig ws bound d leD args eqLen was (STNu d' s xs) (PSTNu lt ld fs eqL pxs) eqC rho fnAll =
    case bound of
        Zero -> case notLtZero (ltLeTrans lt leD) of {}
        Succ bound' -> case fs of
            FSZero -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero args of
                            Refl ->
                                let xs1 = instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs
                                    xs2 = instSTysParams Zero args EInfty xs
                                    wxs1 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs
                                    wxs2 = wfInstPosSTys Zero args EInfty eqLen was pxs
                                    pccXs = posContraToInftyList sig ws bound d leD args eqLen was xs pxs eqC rho
                                    rel = nuDeclCoCont sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 xs2 eqL wxs1 wxs2 [] rho pccXs (lookupDeclCons sig d') wfCons
                                 in MkNuVal (NuFin (nuValFinCoCont Zero rel (\n -> case fnAll n of MkNuVal (NuFin nv) -> nv)))
            FSInfty -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                        Refl -> case lenShiftSTysSizeRaw Zero args of
                            Refl ->
                                let xs1 = instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs
                                    xs2 = instSTysParams Zero args EInfty xs
                                    wxs1 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs
                                    wxs2 = wfInstPosSTys Zero args EInfty eqLen was pxs
                                    pccXs = posContraToInftyList sig ws bound d leD args eqLen was xs pxs eqC rho
                                    rel = nuDeclCoCont sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 xs2 eqL wxs1 wxs2 [] rho pccXs (lookupDeclCons sig d') wfCons
                                 in MkNuVal (NuInfty (\m -> nuValFinCoCont m rel (\n -> case fnAll n of MkNuVal (NuInfty fn) -> fn m)))
            FSVar (LESucc LEZero) -> case isContraJoin Neg (sizePolOfList Zero xs) eqC of
                (_, eqXs) -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case lenInstSTysParamsZero (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pxs of
                            Refl -> case lenShiftSTysSizeRaw Zero args of
                                Refl ->
                                    let xs1 = instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs
                                        xs2 = instSTysParams Zero args EInfty xs
                                        wxs1 = wfInstPosSTys (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pxs
                                        wxs2 = wfInstPosSTys Zero args EInfty eqLen was pxs
                                        pccXs = posContraToInftyList sig ws bound d leD args eqLen was xs pxs eqXs rho
                                        rel = nuDeclCoCont sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 xs2 eqL wxs1 wxs2 [] rho pccXs (lookupDeclCons sig d') wfCons
                                     in MkNuVal
                                            ( NuInfty
                                                ( \m ->
                                                    nuValFinCoCont
                                                        m
                                                        rel
                                                        ( \n ->
                                                            let k = plusN m n
                                                                prAnti = posContraAntiList sig ws bound d leD args eqLen was xs pxs eqXs k n rho (lePlusR m n)
                                                                relAnti = nuDeclAnti sig ws bound' d' (ltSuccToLe (ltLeTrans lt leD)) xs1 xs1 eqL wxs1 (k : rho) (n : rho) prAnti (lookupDeclCons sig d') wfCons
                                                             in case fnAll k of
                                                                    MkNuVal (NuFin nv) -> mapNuValFin k m (lePlusL m n) relAnti nv
                                                        )
                                                )
                                            )

-- | Pointwise 'posContraToInfty' building 'PayloadCoCont' at empty prefix.
posContraToInftyList ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (bound :: Nat) (d :: Nat) ->
    LE d bound ->
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (xs :: List STy) ->
    PosSTys sig d (Succ Zero) arity xs ->
    isContravariant (sizePolOfList Zero xs) :~: True ->
    foreach (rho :: SizeEnv) ->
    PayloadCoCont
        sig
        (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) xs)
        (instSTysParams Zero args EInfty xs)
        []
        rho
posContraToInftyList _ _ _ _ _ _ _ _ [] PSTsNil _ _ = PCCNil
posContraToInftyList sig ws bound d leD args eqLen was (x : xs) (PSTsCons px pxs) eqC rho =
    case isContraJoin (sizePolOf Zero x) (sizePolOfList Zero xs) eqC of
        (eqX, eqXs) ->
            let wx1 = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) (case lenShiftSTysSizeRaw Zero args of Refl -> eqLen) (wfShiftSTysSize Zero was) px
                wx2 = wfInstPosSTy Zero args EInfty eqLen was px
             in mkPayloadCoContCons
                    sig
                    ws
                    (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) x)
                    (instSTyParams Zero args EInfty x)
                    wx1
                    wx2
                    []
                    rho
                    (\fn -> posContraToInfty sig ws bound d leD args eqLen was x px eqX rho fn)
                    (posContraToInftyList sig ws bound d leD args eqLen was xs pxs eqXs rho)

--------------------------------------------------------------------------------
-- Layer C: Parallel type-variable closing and directional SizeSub soundness
--------------------------------------------------------------------------------

-- | Monus subtraction returning @Just (x - k)@ when @k <= x@, and 'Nothing' when @x < k@.
subNat :: Nat -> Nat -> Maybe Nat
subNat Zero x = Just x
subNat (Succ _) Zero = Nothing
subNat (Succ k) (Succ x) = subNat k x

-- | Select between keeping bound variable @x@ or looking up @ts[remX]@.
instSTyTypesVarRes :: List STy -> Nat -> Maybe Nat -> STy
instSTyTypesVarRes _ x Nothing = STVar x
instSTyTypesVarRes ts _ (Just remX) = nthSTy ts remX

-- | @x < k@ implies @subNat k x :~: Nothing@.
subNatLt :: foreach (k :: Nat) (x :: Nat) -> LTNat x k -> subNat k x :~: Nothing
subNatLt Zero _ lt = case lt of {}
subNatLt (Succ _) Zero _ = Refl
subNatLt (Succ k) (Succ x) (LESucc lt) = subNatLt k x lt

-- | @subNat k k :~: Just Zero@.
subNatEq :: foreach (k :: Nat) -> subNat k k :~: Just Zero
subNatEq Zero = Refl
subNatEq (Succ k) = subNatEq k

-- | @subNat k (plusN k r) :~: Just r@.
subNatPlus :: foreach (k :: Nat) (r :: Nat) -> subNat k (plusN k r) :~: Just r
subNatPlus Zero _ = Refl
subNatPlus (Succ k) r = subNatPlus k r

-- | View witnessing @subNat k x = Just r@ and @subNat k (Succ x) = Just (Succ r)@ with @r < tvCount@.
data SubNatGe (k :: Nat) (x :: Nat) (tvCount :: Nat) where
    MkSubNatGe ::
        forall k x tvCount.
        foreach (r :: Nat) ->
        subNat k x :~: Just r ->
        subNat k (Succ x) :~: Just (Succ r) ->
        LTNat r tvCount ->
        SubNatGe k x tvCount

-- | Extract 'SubNatGe' from @k <= x@ and @x < plusN k tvCount@.
subNatGeLt :: foreach (k :: Nat) (x :: Nat) -> LE k x -> LTNat x (plusN k tvCount) -> SubNatGe k x tvCount
subNatGeLt Zero x _ lt = MkSubNatGe x Refl Refl lt
subNatGeLt (Succ _) Zero le _ = case le of {}
subNatGeLt (Succ k) (Succ x) (LESucc le) (LESucc lt) =
    case subNatGeLt k x le lt of
        MkSubNatGe r eq eqS ltR -> MkSubNatGe r eq eqS ltR

-- | Unbounded view witnessing @subNat k x = Just r@ and @subNat k (Succ x) = Just (Succ r)@.
data SubNatGeSimple (k :: Nat) (x :: Nat) where
    MkSubNatGeSimple ::
        forall k x.
        foreach (r :: Nat) ->
        subNat k x :~: Just r ->
        subNat k (Succ x) :~: Just (Succ r) ->
        SubNatGeSimple k x

-- | Extract 'SubNatGeSimple' from @k <= x@.
subNatGe :: foreach (k :: Nat) (x :: Nat) -> LE k x -> SubNatGeSimple k x
subNatGe Zero x _ = MkSubNatGeSimple x Refl Refl
subNatGe (Succ _) Zero le = case le of {}
subNatGe (Succ k) (Succ x) (LESucc le) =
    case subNatGe k x le of
        MkSubNatGeSimple r eq eqS -> MkSubNatGeSimple r eq eqS

-- | Size shifting commutes with 'nthSTy'.
shiftSizeNth :: foreach (c :: Nat) (ts :: List STy) (i :: Nat) -> shiftSTySize c (nthSTy ts i) :~: nthSTy (shiftSTysSize c ts) i
shiftSizeNth _ [] _ = Refl
shiftSizeNth _ (_ : _) Zero = Refl
shiftSizeNth c (_ : rest) (Succ i) = shiftSizeNth c rest i

-- | Size substitution commutes with 'nthSTy'.
substSizeNth :: foreach (c :: Nat) (r :: SizeExpr) (ts :: List STy) (i :: Nat) -> substSTySize c r (nthSTy ts i) :~: nthSTy (substSTysSize c r ts) i
substSizeNth _ _ [] _ = Refl
substSizeNth _ _ (_ : _) Zero = Refl
substSizeNth c r (_ : rest) (Succ i) = substSizeNth c r rest i

-- | Parallel substitution of closed 'SL0' payload types @ts@ into an 'STy'.
instSTyTypes :: Nat -> List STy -> STy -> STy
instSTyTypes k ts (STVar x) = instSTyTypesVarRes ts x (subNat k x)
instSTyTypes _ _ STUnit = STUnit
instSTyTypes _ _ STBool = STBool
instSTyTypes _ _ STNat = STNat
instSTyTypes k ts (STProd a b) = STProd (instSTyTypes k ts a) (instSTyTypes k ts b)
instSTyTypes k ts (STArr a b) = STArr (instSTyTypes k ts a) (instSTyTypes k ts b)
instSTyTypes k ts (STAllSize b) = STAllSize (instSTyTypes k (shiftSTysSize Zero ts) b)
instSTyTypes k ts (STLtArr i s b) = STLtArr i s (instSTyTypes k ts b)
instSTyTypes k ts (STLeArr s1 s2 b) = STLeArr s1 s2 (instSTyTypes k ts b)
instSTyTypes k ts (STDelayed s b) = STDelayed s (instSTyTypes k (shiftSTysSize Zero ts) b)
instSTyTypes k ts (STList s a) = STList s (instSTyTypes k ts a)
instSTyTypes k ts (STMu d s as) = STMu d s (instSTysTypes k ts as)
instSTyTypes k ts (STNu d s as) = STNu d s (instSTysTypes k ts as)
instSTyTypes k ts (STAllType b) = STAllType (instSTyTypes (Succ k) ts b)

-- | Pointwise 'instSTyTypes'.
instSTysTypes :: Nat -> List STy -> List STy -> List STy
instSTysTypes _ _ [] = []
instSTysTypes k ts (a : as) = instSTyTypes k ts a : instSTysTypes k ts as

-- | Length preservation of 'instSTysTypes'.
lenInstSTysTypes :: foreach (k :: Nat) (ts :: List STy) (as :: List STy) -> lenSTys (instSTysTypes k ts as) :~: lenSTys as
lenInstSTysTypes _ _ [] = Refl
lenInstSTysTypes k ts (_ : as) = case lenInstSTysTypes k ts as of Refl -> Refl

-- | Environment of @tvCount@ closed well-formed 'SL0' types.
type TSubEnv :: SSig -> Nat -> List STy -> Type
data TSubEnv sig tvCount ts where
    TSNil :: TSubEnv sig Zero []
    TSCons ::
        forall sig tvCount ts.
        foreach (u :: STy) ->
        WfSTy sig Zero SL0 u ->
        TSubEnv sig tvCount ts ->
        TSubEnv sig (Succ tvCount) (u : ts)

-- | Size-shift every type in a 'TSubEnv'.
shiftTSubEnv :: foreach (c :: Nat) -> TSubEnv sig tvCount ts -> TSubEnv sig tvCount (shiftSTysSize c ts)
shiftTSubEnv _ TSNil = TSNil
shiftTSubEnv c (TSCons u wfu rest) = TSCons (shiftSTySize c u) (wfShiftSTySize c wfu) (shiftTSubEnv c rest)

-- | Closed 'SL0' types are invariant under 'shiftSTyType'.
wfClosedShiftType :: foreach (c :: Nat) -> WfSTy sig Zero SL0 t -> shiftSTyType c t :~: t
wfClosedShiftType _ (WfSTVar lt) = case notLtZero lt of {}
wfClosedShiftType _ WfSTUnit = Refl
wfClosedShiftType _ WfSTBool = Refl
wfClosedShiftType _ WfSTNat = Refl
wfClosedShiftType c (WfSTProd wa wb) = case wfClosedShiftType c wa of
    Refl -> case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTArr wa wb) = case wfClosedShiftType c wa of
    Refl -> case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTAllSize wb) = case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTLtArr wb) = case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTLeArr wb) = case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTDelayed wb) = case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTList wa) = case wfClosedShiftType c wa of Refl -> Refl
wfClosedShiftType c (WfSTMu _ _ was) = case wfClosedShiftTypes c was of Refl -> Refl
wfClosedShiftType c (WfSTNu _ _ was) = case wfClosedShiftTypes c was of Refl -> Refl

-- | Pointwise 'wfClosedShiftType'.
wfClosedShiftTypes :: foreach (c :: Nat) -> WfSTys sig Zero ts -> shiftSTysType c ts :~: ts
wfClosedShiftTypes _ WfSTysNil = Refl
wfClosedShiftTypes c (WfSTysCons wt wts) = case wfClosedShiftType c wt of
    Refl -> case wfClosedShiftTypes c wts of Refl -> Refl

-- | Closed 'SL0' types are invariant under 'substSTyType'.
wfClosedSubstType :: foreach (c :: Nat) (u :: STy) -> WfSTy sig Zero SL0 t -> substSTyType c u t :~: t
wfClosedSubstType _ _ (WfSTVar lt) = case notLtZero lt of {}
wfClosedSubstType _ _ WfSTUnit = Refl
wfClosedSubstType _ _ WfSTBool = Refl
wfClosedSubstType _ _ WfSTNat = Refl
wfClosedSubstType c u (WfSTProd wa wb) = case wfClosedSubstType c u wa of
    Refl -> case wfClosedSubstType c u wb of Refl -> Refl
wfClosedSubstType c u (WfSTArr wa wb) = case wfClosedSubstType c u wa of
    Refl -> case wfClosedSubstType c u wb of Refl -> Refl
wfClosedSubstType c u (WfSTAllSize wb) = case wfClosedSubstType c (shiftSTySize Zero u) wb of Refl -> Refl
wfClosedSubstType c u (WfSTLtArr wb) = case wfClosedSubstType c u wb of Refl -> Refl
wfClosedSubstType c u (WfSTLeArr wb) = case wfClosedSubstType c u wb of Refl -> Refl
wfClosedSubstType c u (WfSTDelayed wb) = case wfClosedSubstType c (shiftSTySize Zero u) wb of Refl -> Refl
wfClosedSubstType c u (WfSTList wa) = case wfClosedSubstType c u wa of Refl -> Refl
wfClosedSubstType c u (WfSTMu _ _ was) = case wfClosedSubstTypes c u was of Refl -> Refl
wfClosedSubstType c u (WfSTNu _ _ was) = case wfClosedSubstTypes c u was of Refl -> Refl

-- | Pointwise 'wfClosedSubstType'.
wfClosedSubstTypes :: foreach (c :: Nat) (u :: STy) -> WfSTys sig Zero ts -> substSTysType c u ts :~: ts
wfClosedSubstTypes _ _ WfSTysNil = Refl
wfClosedSubstTypes c u (WfSTysCons wt wts) = case wfClosedSubstType c u wt of
    Refl -> case wfClosedSubstTypes c u wts of Refl -> Refl

-- | Look up a well-formed closed type from 'TSubEnv'.
lookupTSub :: LTNat x tvCount -> TSubEnv sig tvCount ts -> WfSTy sig Zero SL0 (nthSTy ts x)
lookupTSub (LESucc LEZero) (TSCons _ w _) = w
lookupTSub (LESucc (LESucc lt)) (TSCons _ _ rest) = lookupTSub (LESucc lt) rest

-- | Lift a closed 'SL0' type to any @tvCount@.
wfZeroToAny :: WfSTy sig Zero SL0 t -> WfSTy sig tvCount SL0 t
wfZeroToAny (WfSTVar lt) = case notLtZero lt of {}
wfZeroToAny WfSTUnit = WfSTUnit
wfZeroToAny WfSTBool = WfSTBool
wfZeroToAny WfSTNat = WfSTNat
wfZeroToAny (WfSTProd wa wb) = WfSTProd (wfZeroToAny wa) (wfZeroToAny wb)
wfZeroToAny (WfSTArr wa wb) = WfSTArr (wfZeroToAny wa) (wfZeroToAny wb)
wfZeroToAny (WfSTAllSize wb) = WfSTAllSize (wfZeroToAny wb)
wfZeroToAny (WfSTLtArr wb) = WfSTLtArr (wfZeroToAny wb)
wfZeroToAny (WfSTLeArr wb) = WfSTLeArr (wfZeroToAny wb)
wfZeroToAny (WfSTDelayed wb) = WfSTDelayed (wfZeroToAny wb)
wfZeroToAny (WfSTList wa) = WfSTList (wfZeroToAny wa)
wfZeroToAny (WfSTMu ld eqLen was) = WfSTMu ld eqLen (wfZeroToAnyList was)
wfZeroToAny (WfSTNu ld eqLen was) = WfSTNu ld eqLen (wfZeroToAnyList was)

-- | Pointwise 'wfZeroToAny'.
wfZeroToAnyList :: WfSTys sig Zero ts -> WfSTys sig tvCount ts
wfZeroToAnyList WfSTysNil = WfSTysNil
wfZeroToAnyList (WfSTysCons w ws) = WfSTysCons (wfZeroToAny w) (wfZeroToAnyList ws)

-- | 'instSTyTypes' preserves 'WfSTy' while closing @tvCount@ variables down to @k@.
wfInstSTyTypes ::
    foreach (k :: Nat) (ts :: List STy) (t :: STy) ->
    TSubEnv sig tvCount ts ->
    WfSTy sig (plusN k tvCount) lvl t ->
    WfSTy sig k lvl (instSTyTypes k ts t)
wfInstSTyTypes k ts (STVar x) tenv (WfSTVar lt) = case dich k x of
    DichGt ltXK -> case subNatLt k x ltXK of Refl -> WfSTVar ltXK
    DichLe leKX -> case subNatGeLt k x leKX lt of
        MkSubNatGe _ eq _ ltR -> case eq of Refl -> wfZeroToAny (lookupTSub ltR tenv)
wfInstSTyTypes _ _ STUnit _ WfSTUnit = WfSTUnit
wfInstSTyTypes _ _ STBool _ WfSTBool = WfSTBool
wfInstSTyTypes _ _ STNat _ WfSTNat = WfSTNat
wfInstSTyTypes k ts (STProd a b) tenv (WfSTProd wa wb) =
    WfSTProd (wfInstSTyTypes k ts a tenv wa) (wfInstSTyTypes k ts b tenv wb)
wfInstSTyTypes k ts (STArr a b) tenv (WfSTArr wa wb) =
    WfSTArr (wfInstSTyTypes k ts a tenv wa) (wfInstSTyTypes k ts b tenv wb)
wfInstSTyTypes k ts (STAllSize b) tenv (WfSTAllSize wb) =
    WfSTAllSize (wfInstSTyTypes k (shiftSTysSize Zero ts) b (shiftTSubEnv Zero tenv) wb)
wfInstSTyTypes k ts (STLtArr _ _ b) tenv (WfSTLtArr wb) =
    WfSTLtArr (wfInstSTyTypes k ts b tenv wb)
wfInstSTyTypes k ts (STLeArr _ _ b) tenv (WfSTLeArr wb) =
    WfSTLeArr (wfInstSTyTypes k ts b tenv wb)
wfInstSTyTypes k ts (STDelayed _ b) tenv (WfSTDelayed wb) =
    WfSTDelayed (wfInstSTyTypes k (shiftSTysSize Zero ts) b (shiftTSubEnv Zero tenv) wb)
wfInstSTyTypes k ts (STList _ a) tenv (WfSTList wa) =
    WfSTList (wfInstSTyTypes k ts a tenv wa)
wfInstSTyTypes k ts (STMu _ _ as) tenv (WfSTMu ld eqLen was) =
    WfSTMu ld (case lenInstSTysTypes k ts as of Refl -> eqLen) (wfInstSTysTypes k ts as tenv was)
wfInstSTyTypes k ts (STNu _ _ as) tenv (WfSTNu ld eqLen was) =
    WfSTNu ld (case lenInstSTysTypes k ts as of Refl -> eqLen) (wfInstSTysTypes k ts as tenv was)
wfInstSTyTypes k ts (STAllType b) tenv (WfSTAllType wb) =
    WfSTAllType (wfInstSTyTypes (Succ k) ts b tenv wb)
wfInstSTyTypes k ts t tenv (WfST0To1 w) = WfST0To1 (wfInstSTyTypes k ts t tenv w)

-- | Pointwise 'wfInstSTyTypes'.
wfInstSTysTypes ::
    foreach (k :: Nat) (ts :: List STy) (as :: List STy) ->
    TSubEnv sig tvCount ts ->
    WfSTys sig (plusN k tvCount) as ->
    WfSTys sig k (instSTysTypes k ts as)
wfInstSTysTypes _ _ [] _ WfSTysNil = WfSTysNil
wfInstSTysTypes k ts (a : as) tenv (WfSTysCons wa was) =
    WfSTysCons (wfInstSTyTypes k ts a tenv wa) (wfInstSTysTypes k ts as tenv was)

-- | Helper: @instSTyTypes k (u : ts) (shiftSTyType k t) :~: instSTyTypes k ts t@.
instSTyTypesShiftType ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (t :: STy) ->
    instSTyTypes k (u : ts) (shiftSTyType k t) :~: instSTyTypes k ts t
instSTyTypesShiftType k _ _ (STVar x) = case dich k x of
    DichGt ltXK -> case shiftVarLt k x ltXK of
        Refl -> case subNatLt k x ltXK of Refl -> Refl
    DichLe leKX -> case shiftVarGe k x leKX of
        Refl -> case subNatGe k x leKX of
            MkSubNatGeSimple _ eq eqS -> case eq of
                Refl -> case eqS of Refl -> Refl
instSTyTypesShiftType _ _ _ STUnit = Refl
instSTyTypesShiftType _ _ _ STBool = Refl
instSTyTypesShiftType _ _ _ STNat = Refl
instSTyTypesShiftType k u ts (STProd a b) = case instSTyTypesShiftType k u ts a of
    Refl -> case instSTyTypesShiftType k u ts b of Refl -> Refl
instSTyTypesShiftType k u ts (STArr a b) = case instSTyTypesShiftType k u ts a of
    Refl -> case instSTyTypesShiftType k u ts b of Refl -> Refl
instSTyTypesShiftType k u ts (STAllSize b) = case instSTyTypesShiftType k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b of Refl -> Refl
instSTyTypesShiftType k u ts (STLtArr _ _ b) = case instSTyTypesShiftType k u ts b of Refl -> Refl
instSTyTypesShiftType k u ts (STLeArr _ _ b) = case instSTyTypesShiftType k u ts b of Refl -> Refl
instSTyTypesShiftType k u ts (STDelayed _ b) = case instSTyTypesShiftType k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b of Refl -> Refl
instSTyTypesShiftType k u ts (STList _ a) = case instSTyTypesShiftType k u ts a of Refl -> Refl
instSTyTypesShiftType k u ts (STMu _ _ as) = case instSTysTypesShiftType k u ts as of Refl -> Refl
instSTyTypesShiftType k u ts (STNu _ _ as) = case instSTysTypesShiftType k u ts as of Refl -> Refl
instSTyTypesShiftType k u ts (STAllType b) = case instSTyTypesShiftType (Succ k) u ts b of Refl -> Refl

-- | Pointwise 'instSTyTypesShiftType'.
instSTysTypesShiftType ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (as :: List STy) ->
    instSTysTypes k (u : ts) (shiftSTysType k as) :~: instSTysTypes k ts as
instSTysTypesShiftType _ _ _ [] = Refl
instSTysTypesShiftType k u ts (a : as) = case instSTyTypesShiftType k u ts a of
    Refl -> case instSTysTypesShiftType k u ts as of Refl -> Refl

-- | Substituting a closed 'SL0' type into 'instSTyTypes (Succ k) ts t' extends @ts@.
substInstSTyTypes ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (t :: STy) ->
    WfSTy sig Zero SL0 u ->
    TSubEnv sig tvCount ts ->
    WfSTy sig (Succ (plusN k tvCount)) lvl t ->
    substSTyType k u (instSTyTypes (Succ k) ts t) :~: instSTyTypes k (u : ts) t
substInstSTyTypes k u _ (STVar x) _ tenv (WfSTVar lt) = case tri x k of
    TriLt ltXK -> case subNatLt (Succ k) x (leSuccR ltXK) of
        Refl -> case subNatLt k x ltXK of
            Refl -> case thickLt k x ltXK of Refl -> Refl
    TriEq Refl -> case subNatLt (Succ k) k (leRefl (Succ k)) of
        Refl -> case subNatEq k of
            Refl -> case thickEq k of Refl -> Refl
    TriGt m Refl leKM -> case lt of
        LESucc ltM -> case subNatGeLt k m leKM ltM of
            MkSubNatGe _ eq eqS ltR -> case eq of
                Refl -> case eqS of
                    Refl -> wfClosedSubstType k u (lookupTSub ltR tenv)
substInstSTyTypes _ _ _ STUnit _ _ WfSTUnit = Refl
substInstSTyTypes _ _ _ STBool _ _ WfSTBool = Refl
substInstSTyTypes _ _ _ STNat _ _ WfSTNat = Refl
substInstSTyTypes k u ts (STProd a b) wfu tenv (WfSTProd wa wb) =
    case substInstSTyTypes k u ts a wfu tenv wa of
        Refl -> case substInstSTyTypes k u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts (STArr a b) wfu tenv (WfSTArr wa wb) =
    case substInstSTyTypes k u ts a wfu tenv wa of
        Refl -> case substInstSTyTypes k u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts (STAllSize b) wfu tenv (WfSTAllSize wb) =
    case substInstSTyTypes k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b (wfShiftSTySize Zero wfu) (shiftTSubEnv Zero tenv) wb of
        Refl -> Refl
substInstSTyTypes k u ts (STLtArr _ _ b) wfu tenv (WfSTLtArr wb) =
    case substInstSTyTypes k u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts (STLeArr _ _ b) wfu tenv (WfSTLeArr wb) =
    case substInstSTyTypes k u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts (STDelayed _ b) wfu tenv (WfSTDelayed wb) =
    case substInstSTyTypes k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b (wfShiftSTySize Zero wfu) (shiftTSubEnv Zero tenv) wb of
        Refl -> Refl
substInstSTyTypes k u ts (STList _ a) wfu tenv (WfSTList wa) =
    case substInstSTyTypes k u ts a wfu tenv wa of Refl -> Refl
substInstSTyTypes k u ts (STMu _ _ as) wfu tenv (WfSTMu _ _ was) =
    case substInstSTysTypes k u ts as wfu tenv was of Refl -> Refl
substInstSTyTypes k u ts (STNu _ _ as) wfu tenv (WfSTNu _ _ was) =
    case substInstSTysTypes k u ts as wfu tenv was of Refl -> Refl
substInstSTyTypes k u ts (STAllType b) wfu tenv (WfSTAllType wb) =
    case wfClosedShiftType Zero wfu of
        Refl -> case substInstSTyTypes (Succ k) u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts t wfu tenv (WfST0To1 w) = substInstSTyTypes k u ts t wfu tenv w

-- | Pointwise 'substInstSTyTypes'.
substInstSTysTypes ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (as :: List STy) ->
    WfSTy sig Zero SL0 u ->
    TSubEnv sig tvCount ts ->
    WfSTys sig (Succ (plusN k tvCount)) as ->
    substSTysType k u (instSTysTypes (Succ k) ts as) :~: instSTysTypes k (u : ts) as
substInstSTysTypes _ _ _ [] _ _ WfSTysNil = Refl
substInstSTysTypes k u ts (a : as) wfu tenv (WfSTysCons wa was) =
    case substInstSTyTypes k u ts a wfu tenv wa of
        Refl -> case substInstSTysTypes k u ts as wfu tenv was of Refl -> Refl

-- | Size shifting commutes with 'instSTyTypes'.
shiftSizeInstSTyTypes ::
    foreach (c :: Nat) (k :: Nat) (ts :: List STy) (t :: STy) ->
    shiftSTySize c (instSTyTypes k ts t) :~: instSTyTypes k (shiftSTysSize c ts) (shiftSTySize c t)
shiftSizeInstSTyTypes c k ts (STVar x) = goRes c ts x (subNat k x)
  where
    goRes ::
        foreach (c0 :: Nat) (ts0 :: List STy) (x0 :: Nat) (m :: Maybe Nat) ->
        shiftSTySize c0 (instSTyTypesVarRes ts0 x0 m) :~: instSTyTypesVarRes (shiftSTysSize c0 ts0) x0 m
    goRes _ _ _ Nothing = Refl
    goRes c0 ts0 _ (Just remX) = shiftSizeNth c0 ts0 remX
shiftSizeInstSTyTypes _ _ _ STUnit = Refl
shiftSizeInstSTyTypes _ _ _ STBool = Refl
shiftSizeInstSTyTypes _ _ _ STNat = Refl
shiftSizeInstSTyTypes c k ts (STProd a b) = case shiftSizeInstSTyTypes c k ts a of
    Refl -> case shiftSizeInstSTyTypes c k ts b of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STArr a b) = case shiftSizeInstSTyTypes c k ts a of
    Refl -> case shiftSizeInstSTyTypes c k ts b of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STAllSize b) =
    case shiftSizeInstSTyTypes (Succ c) k (shiftSTysSize Zero ts) b of
        Refl -> case shiftShiftSTysSize @Zero @c LEZero ts of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STLtArr _ _ b) = case shiftSizeInstSTyTypes c k ts b of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STLeArr _ _ b) = case shiftSizeInstSTyTypes c k ts b of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STDelayed _ b) =
    case shiftSizeInstSTyTypes (Succ c) k (shiftSTysSize Zero ts) b of
        Refl -> case shiftShiftSTysSize @Zero @c LEZero ts of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STList _ a) = case shiftSizeInstSTyTypes c k ts a of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STMu _ _ as) = case shiftSizeInstSTysTypes c k ts as of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STNu _ _ as) = case shiftSizeInstSTysTypes c k ts as of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STAllType b) = case shiftSizeInstSTyTypes c (Succ k) ts b of Refl -> Refl

-- | Pointwise 'shiftSizeInstSTyTypes'.
shiftSizeInstSTysTypes ::
    foreach (c :: Nat) (k :: Nat) (ts :: List STy) (as :: List STy) ->
    shiftSTysSize c (instSTysTypes k ts as) :~: instSTysTypes k (shiftSTysSize c ts) (shiftSTysSize c as)
shiftSizeInstSTysTypes _ _ _ [] = Refl
shiftSizeInstSTysTypes c k ts (a : as) = case shiftSizeInstSTyTypes c k ts a of
    Refl -> case shiftSizeInstSTysTypes c k ts as of Refl -> Refl

-- | Size substitution commutes with 'instSTyTypes'.
substSizeInstSTyTypes ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (ts :: List STy) (t :: STy) ->
    substSTySize c r (instSTyTypes k ts t) :~: instSTyTypes k (substSTysSize c r ts) (substSTySize c r t)
substSizeInstSTyTypes c r k ts (STVar x) = goRes c r ts x (subNat k x)
  where
    goRes ::
        foreach (c0 :: Nat) (r0 :: SizeExpr) (ts0 :: List STy) (x0 :: Nat) (m :: Maybe Nat) ->
        substSTySize c0 r0 (instSTyTypesVarRes ts0 x0 m) :~: instSTyTypesVarRes (substSTysSize c0 r0 ts0) x0 m
    goRes _ _ _ _ Nothing = Refl
    goRes c0 r0 ts0 _ (Just remX) = substSizeNth c0 r0 ts0 remX
substSizeInstSTyTypes _ _ _ _ STUnit = Refl
substSizeInstSTyTypes _ _ _ _ STBool = Refl
substSizeInstSTyTypes _ _ _ _ STNat = Refl
substSizeInstSTyTypes c r k ts (STProd a b) = case substSizeInstSTyTypes c r k ts a of
    Refl -> case substSizeInstSTyTypes c r k ts b of Refl -> Refl
substSizeInstSTyTypes c r k ts (STArr a b) = case substSizeInstSTyTypes c r k ts a of
    Refl -> case substSizeInstSTyTypes c r k ts b of Refl -> Refl
substSizeInstSTyTypes c r k ts (STAllSize b) =
    case substSizeInstSTyTypes (Succ c) (shiftSize Zero r) k (shiftSTysSize Zero ts) b of
        Refl -> case shiftSubstSTysSize Zero c LEZero r ts of Refl -> Refl
substSizeInstSTyTypes c r k ts (STLtArr _ _ b) = case substSizeInstSTyTypes c r k ts b of Refl -> Refl
substSizeInstSTyTypes c r k ts (STLeArr _ _ b) = case substSizeInstSTyTypes c r k ts b of Refl -> Refl
substSizeInstSTyTypes c r k ts (STDelayed _ b) =
    case substSizeInstSTyTypes (Succ c) (shiftSize Zero r) k (shiftSTysSize Zero ts) b of
        Refl -> case shiftSubstSTysSize Zero c LEZero r ts of Refl -> Refl
substSizeInstSTyTypes c r k ts (STList _ a) = case substSizeInstSTyTypes c r k ts a of Refl -> Refl
substSizeInstSTyTypes c r k ts (STMu _ _ as) = case substSizeInstSTysTypes c r k ts as of Refl -> Refl
substSizeInstSTyTypes c r k ts (STNu _ _ as) = case substSizeInstSTysTypes c r k ts as of Refl -> Refl
substSizeInstSTyTypes c r k ts (STAllType b) = case substSizeInstSTyTypes c r (Succ k) ts b of Refl -> Refl

-- | Pointwise 'substSizeInstSTyTypes'.
substSizeInstSTysTypes ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (ts :: List STy) (as :: List STy) ->
    substSTysSize c r (instSTysTypes k ts as) :~: instSTysTypes k (substSTysSize c r ts) (substSTysSize c r as)
substSizeInstSTysTypes _ _ _ _ [] = Refl
substSizeInstSTysTypes c r k ts (a : as) = case substSizeInstSTyTypes c r k ts a of
    Refl -> case substSizeInstSTysTypes c r k ts as of Refl -> Refl

-- | @instSTyTypes Zero [] t :~: t@ when @t@ has zero free type variables.
instSTyTypesNil :: foreach (k :: Nat) (t :: STy) -> WfSTy sig k lvl t -> instSTyTypes k [] t :~: t
instSTyTypesNil k (STVar x) (WfSTVar lt) = case subNatLt k x lt of Refl -> Refl
instSTyTypesNil _ STUnit WfSTUnit = Refl
instSTyTypesNil _ STBool WfSTBool = Refl
instSTyTypesNil _ STNat WfSTNat = Refl
instSTyTypesNil k (STProd a b) (WfSTProd wa wb) = case instSTyTypesNil k a wa of
    Refl -> case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STArr a b) (WfSTArr wa wb) = case instSTyTypesNil k a wa of
    Refl -> case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STAllSize b) (WfSTAllSize wb) = case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STLtArr _ _ b) (WfSTLtArr wb) = case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STLeArr _ _ b) (WfSTLeArr wb) = case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STDelayed _ b) (WfSTDelayed wb) = case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STList _ a) (WfSTList wa) = case instSTyTypesNil k a wa of Refl -> Refl
instSTyTypesNil k (STMu _ _ as) (WfSTMu _ _ was) = case instSTysTypesNil k as was of Refl -> Refl
instSTyTypesNil k (STNu _ _ as) (WfSTNu _ _ was) = case instSTysTypesNil k as was of Refl -> Refl
instSTyTypesNil k (STAllType b) (WfSTAllType wb) = case instSTyTypesNil (Succ k) b wb of Refl -> Refl
instSTyTypesNil k t (WfST0To1 w) = instSTyTypesNil k t w

-- | Pointwise 'instSTyTypesNil'.
instSTysTypesNil :: foreach (k :: Nat) (as :: List STy) -> WfSTys sig k as -> instSTysTypes k [] as :~: as
instSTysTypesNil _ [] WfSTysNil = Refl
instSTysTypesNil k (a : as) (WfSTysCons wa was) = case instSTyTypesNil k a wa of
    Refl -> case instSTysTypesNil k as was of Refl -> Refl

-- | Soundness of Level-0 directional 'SizeSub' (no symmetry rule).
sizeSubSound0 ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (ctx :: SizeCtx) (tvCount :: Nat) (ts :: List STy) (a :: STy) (b :: STy) ->
    TSubEnv sig tvCount ts ->
    SizeSub sig ctx tvCount SL0 a b ->
    foreach (rho :: SizeEnv) ->
    SizeEnvOk ctx rho ->
    Red0 sig (instSTyTypes Zero ts a) rho e ->
    Red0 sig (instSTyTypes Zero ts b) rho e
sizeSubSound0 sig ws ctx tvCount ts a b tenv sub rho ok r = case sub of
    SubRefl -> r
    SubTrans mid _ sub1 sub2 ->
        sizeSubSound0 sig ws ctx tvCount ts mid b tenv sub2 rho ok (sizeSubSound0 sig ws ctx tvCount ts a mid tenv sub1 rho ok r)
    SubProd subA subB -> case a of
        STProd a1 b1 -> case b of
            STProd a2 b2 ->
                mapRedProd
                    (\rx -> sizeSubSound0 sig ws ctx tvCount ts a1 a2 tenv subA rho ok rx)
                    (\rx -> sizeSubSound0 sig ws ctx tvCount ts b1 b2 tenv subB rho ok rx)
                    r
    SubFun subA subB -> case a of
        STArr a1 b1 -> case b of
            STArr a2 b2 -> case r of
                MkRedArr norm fn ->
                    MkRedArr
                        norm
                        ( \x rx2 ->
                            sizeSubSound0
                                sig
                                ws
                                ctx
                                tvCount
                                ts
                                b1
                                b2
                                tenv
                                subB
                                rho
                                ok
                                (fn x (sizeSubSound0 sig ws ctx tvCount ts a2 a1 tenv subA rho ok rx2))
                        )
    SubList leS subA -> case a of
        STList s1 a1 -> case b of
            STList s2 a2 -> case r of
                MkSListVal sl ->
                    MkSListVal
                        ( mapSListOrd
                            (evalExtSize rho s1)
                            (sizeLeSound rho s1 s2 ok leS)
                            (\rx -> sizeSubSound0 sig ws ctx tvCount ts a1 a2 tenv subA rho ok rx)
                            sl
                        )
    SubInd ld eqLen was1 was2 leS subAs -> case a of
        STMu d s1 as1 -> case b of
            STMu _ s2 as2 -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysTypes Zero ts as1 of
                        Refl -> case r of
                            MkMuVal mv ->
                                MkMuVal
                                    ( mapMuValOrd
                                        (evalExtSize rho s1)
                                        ( muDeclEnvMap
                                            sig
                                            ws
                                            (lenSSig sig)
                                            d
                                            (ltToLe (lookupLtLen ld))
                                            (instSTysTypes Zero ts as1)
                                            (instSTysTypes Zero ts as2)
                                            eqLen
                                            rho
                                            rho
                                            (sizeSubPayload sig ws ctx tvCount ts as1 as2 tenv was1 was2 subAs rho ok)
                                            (lookupDeclCons sig d)
                                            wfCons
                                        )
                                        (sizeLeSound rho s1 s2 ok leS)
                                        mv
                                    )
    SubCoind ld eqLen was1 was2 leS subAs -> case a of
        STNu d s1 as1 -> case b of
            STNu _ s2 as2 -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysTypes Zero ts as1 of
                        Refl -> case r of
                            MkNuVal nv ->
                                MkNuVal
                                    ( mapNuValOrd
                                        (evalExtSize rho s1)
                                        (evalExtSize rho s2)
                                        (sizeLeSound rho s2 s1 ok leS)
                                        ( nuDeclAnti
                                            sig
                                            ws
                                            (lenSSig sig)
                                            d
                                            (ltToLe (lookupLtLen ld))
                                            (instSTysTypes Zero ts as1)
                                            (instSTysTypes Zero ts as2)
                                            eqLen
                                            (wfInstSTysTypes Zero ts as2 tenv was2)
                                            rho
                                            rho
                                            (sizeSubPayload sig ws ctx tvCount ts as1 as2 tenv was1 was2 subAs rho ok)
                                            (lookupDeclCons sig d)
                                            wfCons
                                        )
                                        nv
                                    )
    SubDelay leS subB -> case a of
        STDelayed s1 b1 -> case b of
            STDelayed s2 b2 -> case r of
                MkRedDelay norm fn ->
                    let leOrd = sizeLeSound rho s2 s1 ok leS
                     in MkRedDelay
                            norm
                            ( \m lt2 ->
                                let lt1 = natInfLTLETrans lt2 leOrd
                                    ok' =
                                        SEOConsLt
                                            (case evalExtSizeShift Zero m rho s2 of Refl -> lt2)
                                            (sizeEnvOkShift m rho ctx ok)
                                 in sizeSubSound0
                                        sig
                                        ws
                                        (CstLt (SVar Zero) (shiftExtSize Zero s2) : shiftSizeCtx Zero ctx)
                                        tvCount
                                        (shiftSTysSize Zero ts)
                                        b1
                                        b2
                                        (shiftTSubEnv Zero tenv)
                                        subB
                                        (m : rho)
                                        ok'
                                        (fn m lt1)
                            )
    SubAllSize subB -> case a of
        STAllSize b1 -> case b of
            STAllSize b2 -> case r of
                MkRedAllSize norm fn ->
                    MkRedAllSize
                        norm
                        ( \m ->
                            sizeSubSound0
                                sig
                                ws
                                (shiftSizeCtx Zero ctx)
                                tvCount
                                (shiftSTysSize Zero ts)
                                b1
                                b2
                                (shiftTSubEnv Zero tenv)
                                subB
                                (m : rho)
                                (sizeEnvOkShift m rho ctx ok)
                                (fn m)
                        )
    SubLtArr lt1 subB -> case a of
        STLtArr i1 s1 b1 -> case b of
            STLtArr i2 s2 b2 -> case r of
                MkRedLtArr norm fn ->
                    MkRedLtArr
                        norm
                        ( \lt2 ->
                            let ok' = SEOConsLt lt2 ok
                             in sizeSubSound0 sig ws (CstLt i2 s2 : ctx) tvCount ts b1 b2 tenv subB rho ok' (fn (sizeLtSound rho i1 s1 ok' lt1))
                        )
    SubLeArr le1 subB -> case a of
        STLeArr l1 r1 b1 -> case b of
            STLeArr l2 r2 b2 -> case r of
                MkRedLeArr norm fn ->
                    MkRedLeArr
                        norm
                        ( \le2 ->
                            let ok' = SEOConsLe le2 ok
                             in sizeSubSound0 sig ws (CstLe l2 r2 : ctx) tvCount ts b1 b2 tenv subB rho ok' (fn (sizeLeSound rho l1 r1 ok' le1))
                        )

-- | Build covariant 'PayloadRel' from 'SizeSubList'.
sizeSubPayload ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (ctx :: SizeCtx) (tvCount :: Nat) (ts :: List STy) (as1 :: List STy) (as2 :: List STy) ->
    TSubEnv sig tvCount ts ->
    WfSTys sig tvCount as1 ->
    WfSTys sig tvCount as2 ->
    SizeSubList sig ctx tvCount as1 as2 ->
    foreach (rho :: SizeEnv) ->
    SizeEnvOk ctx rho ->
    PayloadRel sig (instSTysTypes Zero ts as1) (instSTysTypes Zero ts as2) rho rho
sizeSubPayload _ _ _ _ _ [] [] _ WfSTysNil WfSTysNil SubListNil _ _ = PRNil
sizeSubPayload sig ws ctx tvCount ts (a1 : as1) (a2 : as2) tenv (WfSTysCons wa1 was1) (WfSTysCons wa2 was2) (SubListCons subA subAs) rho ok =
    mkPayloadRelCons
        sig
        ws
        (instSTyTypes Zero ts a1)
        (instSTyTypes Zero ts a2)
        (wfInstSTyTypes Zero ts a1 tenv wa1)
        (wfInstSTyTypes Zero ts a2 tenv wa2)
        rho
        rho
        (\rx -> sizeSubSound0 sig ws ctx tvCount ts a1 a2 tenv subA rho ok rx)
        (sizeSubPayload sig ws ctx tvCount ts as1 as2 tenv was1 was2 subAs rho ok)

-- | Soundness of Level-1 directional 'SizeSub'.
sizeSubSound1 ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (ctx :: SizeCtx) (tvCount :: Nat) (ts :: List STy) (a :: STy) (b :: STy) ->
    TSubEnv sig tvCount ts ->
    SizeSub sig ctx tvCount SL1 a b ->
    WfSTy sig tvCount SL1 a ->
    WfSTy sig tvCount SL1 b ->
    foreach (rho :: SizeEnv) ->
    SizeEnvOk ctx rho ->
    Red1 sig rho (instSTyTypes Zero ts a) e ->
    Red1 sig rho (instSTyTypes Zero ts b) e
sizeSubSound1 sig ws ctx tvCount ts a b tenv sub wfA wfB rho ok r = case sub of
    SubRefl -> r
    Sub0To1 wfa wfb sub0 ->
        let wfa' = wfInstSTyTypes Zero ts a tenv wfa
            wfb' = wfInstSTyTypes Zero ts b tenv wfb
         in R1Base wfb' (sizeSubSound0 sig ws ctx tvCount ts a b tenv sub0 rho ok (red1ToRed0 wfa' r))
    SubTrans mid wfMid sub1 sub2 ->
        sizeSubSound1 sig ws ctx tvCount ts mid b tenv sub2 wfMid wfB rho ok (sizeSubSound1 sig ws ctx tvCount ts a mid tenv sub1 wfA wfMid rho ok r)
    SubFun subA subB -> case a of
        STArr a1 b1 -> case b of
            STArr a2 b2 -> case wfExtractArr wfA of
                (_, wfb1) -> case wfExtractArr wfB of
                    (wfa2, wfb2) ->
                        R1Arr
                            (wfInstSTyTypes Zero ts a2 tenv wfa2)
                            (red1Norm @sig (STArr (instSTyTypes Zero ts a1) (instSTyTypes Zero ts b1)) r)
                            ( \x rx2 ->
                                sizeSubSound1
                                    sig
                                    ws
                                    ctx
                                    tvCount
                                    ts
                                    b1
                                    b2
                                    tenv
                                    subB
                                    wfb1
                                    wfb2
                                    rho
                                    ok
                                    (redAtApp @sig SL1 x r (sizeSubSound0 sig ws ctx tvCount ts a2 a1 tenv subA rho ok rx2))
                            )
    SubAllSize subB -> case a of
        STAllSize b1 -> case b of
            STAllSize b2 ->
                let wfb1 = wfExtractAllSize wfA
                    wfb2 = wfExtractAllSize wfB
                 in R1AllSize
                        (red1Norm @sig (STAllSize (instSTyTypes Zero (shiftSTysSize Zero ts) b1)) r)
                        ( \m ->
                            sizeSubSound1
                                sig
                                ws
                                (shiftSizeCtx Zero ctx)
                                tvCount
                                (shiftSTysSize Zero ts)
                                b1
                                b2
                                (shiftTSubEnv Zero tenv)
                                subB
                                wfb1
                                wfb2
                                (m : rho)
                                (sizeEnvOkShift m rho ctx ok)
                                (redAtSApp @sig SL1 m r)
                        )
    SubLtArr lt1 subB -> case a of
        STLtArr i1 s1 b1 -> case b of
            STLtArr i2 s2 b2 ->
                let wfb1 = wfExtractLtArr wfA
                    wfb2 = wfExtractLtArr wfB
                 in R1LtArr
                        (red1Norm @sig (STLtArr i1 s1 (instSTyTypes Zero ts b1)) r)
                        ( \lt2 ->
                            let ok' = SEOConsLt lt2 ok
                             in sizeSubSound1
                                    sig
                                    ws
                                    (CstLt i2 s2 : ctx)
                                    tvCount
                                    ts
                                    b1
                                    b2
                                    tenv
                                    subB
                                    wfb1
                                    wfb2
                                    rho
                                    ok'
                                    (redAtLtApp @sig SL1 r (sizeLtSound rho i1 s1 ok' lt1))
                        )
    SubLeArr le1 subB -> case a of
        STLeArr l1 r1 b1 -> case b of
            STLeArr l2 r2 b2 ->
                let wfb1 = wfExtractLeArr wfA
                    wfb2 = wfExtractLeArr wfB
                 in R1LeArr
                        (red1Norm @sig (STLeArr l1 r1 (instSTyTypes Zero ts b1)) r)
                        ( \le2 ->
                            let ok' = SEOConsLe le2 ok
                             in sizeSubSound1
                                    sig
                                    ws
                                    (CstLe l2 r2 : ctx)
                                    tvCount
                                    ts
                                    b1
                                    b2
                                    tenv
                                    subB
                                    wfb1
                                    wfb2
                                    rho
                                    ok'
                                    (redAtLeApp @sig SL1 r (sizeLeSound rho l1 r1 ok' le1))
                        )
    SubAllType subB -> case a of
        STAllType b1 -> case b of
            STAllType b2 ->
                let wfb1 = wfExtractAllType wfA
                    wfb2 = wfExtractAllType wfB
                 in case r of
                        R1Base wfSub _ -> case wfSub of {}
                        R1AllType norm fn ->
                            R1AllType
                                norm
                                ( \u wfu ->
                                    case substInstSTyTypes Zero u ts b1 wfu tenv wfb1 of
                                        Refl -> case substInstSTyTypes Zero u ts b2 wfu tenv wfb2 of
                                            Refl ->
                                                sizeSubSound1
                                                    sig
                                                    ws
                                                    ctx
                                                    (Succ tvCount)
                                                    (u : ts)
                                                    b1
                                                    b2
                                                    (TSCons u wfu tenv)
                                                    subB
                                                    wfb1
                                                    wfb2
                                                    rho
                                                    ok
                                                    (fn u wfu)
                                )

-- | Unified directional 'SizeSub' soundness at 'SLevel'.
sizeSubSoundAt ::
    forall e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (lvl :: SLevel) (ctx :: SizeCtx) (tvCount :: Nat) (ts :: List STy) (a :: STy) (b :: STy) ->
    TSubEnv sig tvCount ts ->
    SizeSub sig ctx tvCount lvl a b ->
    WfSTy sig tvCount lvl a ->
    WfSTy sig tvCount lvl b ->
    foreach (rho :: SizeEnv) ->
    SizeEnvOk ctx rho ->
    RedAt sig lvl rho (instSTyTypes Zero ts a) e ->
    RedAt sig lvl rho (instSTyTypes Zero ts b) e
sizeSubSoundAt sig ws SL0 ctx tvCount ts a b tenv sub _ _ rho ok r =
    sizeSubSound0 sig ws ctx tvCount ts a b tenv sub rho ok r
sizeSubSoundAt sig ws SL1 ctx tvCount ts a b tenv sub wfa wfb rho ok r =
    sizeSubSound1 sig ws ctx tvCount ts a b tenv sub wfa wfb rho ok r

--------------------------------------------------------------------------------
-- Section 5: Mu/Nu fold-unfold, closing substitution, fundamental theorem, and API
--------------------------------------------------------------------------------

-- | Append two lists of types.
appendSTys :: List STy -> List STy -> List STy
appendSTys [] ys = ys
appendSTys (x : xs) ys = x : appendSTys xs ys

-- | @nthSTy (appendSTys xs ys) (lenSTys xs)@ looks up the head of @ys@.
nthAppendLen :: foreach (xs :: List STy) (y :: STy) (ys :: List STy) -> nthSTy (appendSTys xs (y : ys)) (lenSTys xs) :~: y
nthAppendLen [] _ _ = Refl
nthAppendLen (_ : xs) y ys = nthAppendLen xs y ys

-- | Instantiating 'paramVarsFrom' recovers the suffix argument list.
instParamVarsFrom ::
    foreach (k :: Nat) (s :: ExtSizeExpr) (pre :: List STy) (suf :: List STy) ->
    instSTysParams k (appendSTys pre suf) s (paramVarsFrom (lenSTys pre) (lenSTys suf)) :~: suf
instParamVarsFrom _ _ _ [] = Refl
instParamVarsFrom k s pre (y : suf) =
    case nthAppendLen pre y suf of
        Refl -> case appendSnoc pre y suf of
            Refl -> case lenAppendSnoc pre y of
                Refl -> case instParamVarsFrom k s (appendSTys pre [y]) suf of Refl -> Refl
  where
    appendSnoc :: foreach (a :: List STy) (x :: STy) (b :: List STy) -> appendSTys (appendSTys a [x]) b :~: appendSTys a (x : b)
    appendSnoc [] _ _ = Refl
    appendSnoc (_ : a) x b = case appendSnoc a x b of Refl -> Refl
    lenAppendSnoc :: foreach (a :: List STy) (x :: STy) -> lenSTys (appendSTys a [x]) :~: Succ (lenSTys a)
    lenAppendSnoc [] _ = Refl
    lenAppendSnoc (_ : a) x = case lenAppendSnoc a x of Refl -> Refl

-- | Instantiating 'paramVars arity' with @args@ of length @arity@ yields @args@.
instParamVars ::
    foreach (k :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    instSTysParams k args s (paramVars arity) :~: args
instParamVars k args s Refl = instParamVarsFrom k s [] args

-- | Helper: @nthSTy (instSTysTypes k ts args) x :~: instSTyTypes k ts (nthSTy args x)@.
nthInstSTysTypes ::
    foreach (k :: Nat) (ts :: List STy) (args :: List STy) ->
    LTNat x arity ->
    lenSTys args :~: arity ->
    instSTyTypes k ts (nthSTy args x) :~: nthSTy (instSTysTypes k ts args) x
nthInstSTysTypes _ _ (_ : _) (LESucc LEZero) Refl = Refl
nthInstSTysTypes k ts (_ : args) (LESucc (LESucc lt)) Refl = nthInstSTysTypes k ts args (LESucc lt) Refl

-- | Closed 'PosSTy sig d Zero Zero' is invariant under 'instSTyTypes'.
posZeroInstTypes ::
    foreach (k :: Nat) (ts :: List STy) ->
    PosSTy sig d Zero Zero f ->
    instSTyTypes k ts f :~: f
posZeroInstTypes _ _ (PSTVar lt) = case notLtZero lt of {}
posZeroInstTypes _ _ PSTUnit = Refl
posZeroInstTypes _ _ PSTBool = Refl
posZeroInstTypes _ _ PSTNat = Refl
posZeroInstTypes k ts (PSTProd a b) = case posZeroInstTypes k ts a of
    Refl -> case posZeroInstTypes k ts b of Refl -> Refl
posZeroInstTypes k ts (PSTArr a b) = case posZeroInstTypes k ts a of
    Refl -> case posZeroInstTypes k ts b of Refl -> Refl
posZeroInstTypes k ts (PSTList _ a) = case posZeroInstTypes k ts a of Refl -> Refl
posZeroInstTypes k ts (PSTMu _ _ _ _ xs) = case posZeroInstTypesList k ts xs of Refl -> Refl
posZeroInstTypes k ts (PSTNu _ _ _ _ xs) = case posZeroInstTypesList k ts xs of Refl -> Refl

-- | Pointwise 'posZeroInstTypes'.
posZeroInstTypesList ::
    foreach (k :: Nat) (ts :: List STy) ->
    PosSTys sig d Zero Zero fs ->
    instSTysTypes k ts fs :~: fs
posZeroInstTypesList _ _ PSTsNil = Refl
posZeroInstTypesList k ts (PSTsCons f fs) = case posZeroInstTypes k ts f of
    Refl -> case posZeroInstTypesList k ts fs of Refl -> Refl

-- | 'instSTyTypes' commutes with 'instSTyParams' on 'PosSTy'.
instTypesInstPos ::
    foreach (k :: Nat) (ts :: List STy) (kp :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    PosSTy sig d sd arity f ->
    instSTyTypes k ts (instSTyParams kp args s f) :~: instSTyParams kp (instSTysTypes k ts args) s f
instTypesInstPos k ts _ args _ eqLen (PSTVar lt) = nthInstSTysTypes k ts args lt eqLen
instTypesInstPos _ _ _ _ _ _ PSTUnit = Refl
instTypesInstPos _ _ _ _ _ _ PSTBool = Refl
instTypesInstPos _ _ _ _ _ _ PSTNat = Refl
instTypesInstPos k ts kp args s eqLen (PSTProd a b) = case instTypesInstPos k ts kp args s eqLen a of
    Refl -> case instTypesInstPos k ts kp args s eqLen b of Refl -> Refl
instTypesInstPos k ts kp args s eqLen (PSTArr a b) = case posZeroNoArgs kp args s a of
    Refl -> case posZeroNoArgs kp (instSTysTypes k ts args) s a of
        Refl -> case posZeroInstTypes k ts a of
            Refl -> case instTypesInstPos k ts kp args s eqLen b of Refl -> Refl
instTypesInstPos k ts kp args s eqLen (PSTList _ a) = case instTypesInstPos k ts kp args s eqLen a of Refl -> Refl
instTypesInstPos k ts kp args s eqLen (PSTMu _ _ _ _ xs) = case instTypesInstPosList k ts kp args s eqLen xs of Refl -> Refl
instTypesInstPos k ts kp args s eqLen (PSTNu _ _ _ _ xs) = case instTypesInstPosList k ts kp args s eqLen xs of Refl -> Refl

-- | Pointwise 'instTypesInstPos'.
instTypesInstPosList ::
    foreach (k :: Nat) (ts :: List STy) (kp :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    PosSTys sig d sd arity fs ->
    instSTysTypes k ts (instSTysParams kp args s fs) :~: instSTysParams kp (instSTysTypes k ts args) s fs
instTypesInstPosList _ _ _ _ _ _ PSTsNil = Refl
instTypesInstPosList k ts kp args s eqLen (PSTsCons f fs) = case instTypesInstPos k ts kp args s eqLen f of
    Refl -> case instTypesInstPosList k ts kp args s eqLen fs of Refl -> Refl

-- | 'instSTyTypes' commutes with 'instSTyParams' on 'MuFieldOk'.
instTypesInstMuField ::
    foreach (k :: Nat) (ts :: List STy) (kp :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    MuFieldOk sig d arity hasEx f ->
    instSTyTypes k ts (instSTyParams kp args s f) :~: instSTyParams kp (instSTysTypes k ts args) s f
instTypesInstMuField k ts kp args s eqLen (MFBase pf) = instTypesInstPos k ts kp args s eqLen pf
instTypesInstMuField k ts kp args s eqLen (MFBaseEx _ pf) = instTypesInstPos k ts kp args s eqLen pf
instTypesInstMuField k ts kp args s eqLen MFSelf =
    case instParamVars kp args s eqLen of
        Refl -> case instParamVars kp (instSTysTypes k ts args) s (case lenInstSTysTypes k ts args of Refl -> eqLen) of Refl -> Refl
instTypesInstMuField k ts kp args s eqLen (MFListSelf _ pin) = case instTypesInstMuField k ts kp args s eqLen pin of Refl -> Refl
instTypesInstMuField k ts kp args s eqLen (MFProd pa pb) = case instTypesInstMuField k ts kp args s eqLen pa of
    Refl -> case instTypesInstMuField k ts kp args s eqLen pb of Refl -> Refl
instTypesInstMuField k ts kp args s eqLen (MFArr pa pb) = case posZeroNoArgs kp args s pa of
    Refl -> case posZeroNoArgs kp (instSTysTypes k ts args) s pa of
        Refl -> case posZeroInstTypes k ts pa of
            Refl -> case instTypesInstMuField k ts kp args s eqLen pb of Refl -> Refl

-- | Pointwise 'instTypesInstMuField'.
instTypesInstMuFields ::
    foreach (k :: Nat) (ts :: List STy) (kp :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    MuFieldsOk sig d arity hasEx fs ->
    instSTysTypes k ts (instSTysParams kp args s fs) :~: instSTysParams kp (instSTysTypes k ts args) s fs
instTypesInstMuFields _ _ _ _ _ _ MFsNil = Refl
instTypesInstMuFields k ts kp args s eqLen (MFsCons f fs) = case instTypesInstMuField k ts kp args s eqLen f of
    Refl -> case instTypesInstMuFields k ts kp args s eqLen fs of Refl -> Refl

-- | 'instSTyTypes' commutes with 'instSTyParams Zero' on 'NuFieldOk'.
instTypesInstNuField ::
    foreach (k :: Nat) (ts :: List STy) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    NuFieldOk sig d arity f ->
    instSTyTypes k ts (instSTyParams Zero args s f) :~: instSTyParams Zero (instSTysTypes k ts args) s f
instTypesInstNuField k ts args s eqLen (NFBase _ pf) = instTypesInstPos k ts Zero args s eqLen pf
instTypesInstNuField k ts args s eqLen NFDelaySelf =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case lenShiftSTysSizeRaw Zero (instSTysTypes k ts args) of
            Refl -> case lenInstSTysTypes k ts args of
                Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) eqLen of
                    Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero (instSTysTypes k ts args)) (shiftExtSize Zero s) eqLen of
                        Refl -> case shiftSizeInstSTysTypes Zero k ts args of Refl -> Refl
instTypesInstNuField k ts args s eqLen (NFDelayArr pa) =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case lenShiftSTysSizeRaw Zero (instSTysTypes k ts args) of
            Refl -> case lenInstSTysTypes k ts args of
                Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) pa of
                    Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero (instSTysTypes k ts args)) (shiftExtSize Zero s) pa of
                        Refl -> case posZeroInstTypes k (shiftSTysSize Zero ts) pa of
                            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) eqLen of
                                Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero (instSTysTypes k ts args)) (shiftExtSize Zero s) eqLen of
                                    Refl -> case shiftSizeInstSTysTypes Zero k ts args of Refl -> Refl

-- | Pointwise 'instTypesInstNuField'.
instTypesInstNuFields ::
    foreach (k :: Nat) (ts :: List STy) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    NuFieldsOk sig d arity fs ->
    instSTysTypes k ts (instSTysParams Zero args s fs) :~: instSTysParams Zero (instSTysTypes k ts args) s fs
instTypesInstNuFields _ _ _ _ _ NFsNil = Refl
instTypesInstNuFields k ts args s eqLen (NFsCons f fs) = case instTypesInstNuField k ts args s eqLen f of
    Refl -> case instTypesInstNuFields k ts args s eqLen fs of Refl -> Refl

-- | 'instSTyTypes' distributes over 'sFunTys'.
instTypesFunTys ::
    foreach (k :: Nat) (ts :: List STy) (xs :: List STy) (r :: STy) ->
    instSTyTypes k ts (sFunTys xs r) :~: sFunTys (instSTysTypes k ts xs) (instSTyTypes k ts r)
instTypesFunTys _ _ [] _ = Refl
instTypesFunTys k ts (_ : xs) r = case instTypesFunTys k ts xs r of Refl -> Refl

-- | 'instSTyTypes' commutes with 'instConFields' on well-formed inductive constructors.
instTypesInstConMu ::
    foreach (ts :: List STy) (hasEx :: Bool) (args :: List STy) (s :: ExtSizeExpr) (j :: SizeExpr) (fs :: List STy) ->
    lenSTys args :~: arity ->
    MuFieldsOk sig d arity hasEx fs ->
    instSTysTypes Zero ts (instConFields hasEx args s j fs) :~: instConFields hasEx (instSTysTypes Zero ts args) s j fs
instTypesInstConMu ts False args s _ _ eqLen mfs = instTypesInstMuFields Zero ts Zero args s eqLen mfs
instTypesInstConMu ts True args s j fs eqLen mfs =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case substSizeInstSTysTypes Zero j Zero (shiftSTysSize Zero ts) (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) fs) of
            Refl -> case substShiftSTysSize Zero j ts of
                Refl -> case instTypesInstMuFields Zero (shiftSTysSize Zero ts) (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) eqLen mfs of
                    Refl -> case shiftSizeInstSTysTypes Zero Zero ts args of Refl -> Refl

-- | 'instSTyTypes' commutes with 'conAltTy' on well-formed inductive constructors.
instTypesConAltMu ::
    foreach (ts :: List STy) (args :: List STy) (s :: ExtSizeExpr) (hasEx :: Bool) (fs :: List STy) (r :: STy) ->
    lenSTys args :~: arity ->
    MuFieldsOk sig d arity hasEx fs ->
    instSTyTypes Zero ts (conAltTy args s (MkSCon hasEx fs) r)
        :~: conAltTy (instSTysTypes Zero ts args) s (MkSCon hasEx fs) (instSTyTypes Zero ts r)
instTypesConAltMu ts args s False fs r eqLen mfs =
    case instTypesFunTys Zero ts (instConFields False args s Size0 fs) r of
        Refl -> case instTypesInstConMu ts False args s Size0 fs eqLen mfs of Refl -> Refl
instTypesConAltMu ts args s True fs r eqLen mfs =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instTypesFunTys Zero (shiftSTysSize Zero ts) (instConFields True (shiftSTysSize Zero args) (shiftExtSize Zero s) (SVar Zero) fs) (shiftSTySize Zero r) of
            Refl -> case instTypesInstConMu (shiftSTysSize Zero ts) True (shiftSTysSize Zero args) (shiftExtSize Zero s) (SVar Zero) fs eqLen mfs of
                Refl -> case shiftSizeInstSTysTypes Zero Zero ts args of
                    Refl -> case shiftSizeInstSTyTypes Zero Zero ts r of Refl -> Refl

-- | 'instSTyTypes' commutes with 'conAltTy' on well-formed coinductive constructors.
instTypesConAltNu ::
    foreach (ts :: List STy) (args :: List STy) (s :: ExtSizeExpr) (fs :: List STy) (r :: STy) ->
    lenSTys args :~: arity ->
    NuFieldsOk sig d arity fs ->
    instSTyTypes Zero ts (conAltTy args s (MkSCon False fs) r)
        :~: conAltTy (instSTysTypes Zero ts args) s (MkSCon False fs) (instSTyTypes Zero ts r)
instTypesConAltNu ts args s fs r eqLen nfs =
    case instTypesFunTys Zero ts (instSTysParams Zero args s fs) r of
        Refl -> case instTypesInstNuFields Zero ts args s eqLen nfs of Refl -> Refl

-- | Helper: 'instSTyParams Zero' ignores @s@ on depth-0 'PosSTy'.
posZeroIgnoreS ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    PosSTy sig d Zero arity f ->
    instSTyParams Zero args s f :~: instSTyParams Zero args (EFin Size0) f
posZeroIgnoreS _ _ (PSTVar _) = Refl
posZeroIgnoreS _ _ PSTUnit = Refl
posZeroIgnoreS _ _ PSTBool = Refl
posZeroIgnoreS _ _ PSTNat = Refl
posZeroIgnoreS args s (PSTProd a b) = case posZeroIgnoreS args s a of
    Refl -> case posZeroIgnoreS args s b of Refl -> Refl
posZeroIgnoreS args s (PSTArr a b) = case posZeroNoArgs Zero args s a of
    Refl -> case posZeroNoArgs Zero args (EFin Size0) a of
        Refl -> case posZeroIgnoreS args s b of Refl -> Refl
posZeroIgnoreS args s (PSTList fs a) = case fs of
    FSZero -> case posZeroIgnoreS args s a of Refl -> Refl
    FSInfty -> case posZeroIgnoreS args s a of Refl -> Refl
    FSVar lt -> case notLtZero lt of {}
posZeroIgnoreS args s (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> case posZeroIgnoreSList args s xs of Refl -> Refl
    FSInfty -> case posZeroIgnoreSList args s xs of Refl -> Refl
    FSVar lt -> case notLtZero lt of {}
posZeroIgnoreS args s (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> case posZeroIgnoreSList args s xs of Refl -> Refl
    FSInfty -> case posZeroIgnoreSList args s xs of Refl -> Refl
    FSVar lt -> case notLtZero lt of {}

-- | Pointwise 'posZeroIgnoreS'.
posZeroIgnoreSList ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    PosSTys sig d Zero arity fs ->
    instSTysParams Zero args s fs :~: instSTysParams Zero args (EFin Size0) fs
posZeroIgnoreSList _ _ PSTsNil = Refl
posZeroIgnoreSList args s (PSTsCons f fs) = case posZeroIgnoreS args s f of
    Refl -> case posZeroIgnoreSList args s fs of Refl -> Refl

-- | Helper: 'instSTyParams (Succ Zero)' ignores @s@ on depth-1 'PosSTy'.
posOneIgnoreS ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    PosSTy sig d (Succ Zero) arity f ->
    instSTyParams (Succ Zero) args s f :~: instSTyParams (Succ Zero) args (EFin Size0) f
posOneIgnoreS _ _ (PSTVar _) = Refl
posOneIgnoreS _ _ PSTUnit = Refl
posOneIgnoreS _ _ PSTBool = Refl
posOneIgnoreS _ _ PSTNat = Refl
posOneIgnoreS args s (PSTProd a b) = case posOneIgnoreS args s a of
    Refl -> case posOneIgnoreS args s b of Refl -> Refl
posOneIgnoreS args s (PSTArr a b) = case posZeroNoArgs (Succ Zero) args s a of
    Refl -> case posZeroNoArgs (Succ Zero) args (EFin Size0) a of
        Refl -> case posOneIgnoreS args s b of Refl -> Refl
posOneIgnoreS args s (PSTList fs a) = case fs of
    FSZero -> case posOneIgnoreS args s a of Refl -> Refl
    FSInfty -> case posOneIgnoreS args s a of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneIgnoreS args s a of Refl -> Refl
posOneIgnoreS args s (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> case posOneIgnoreSList args s xs of Refl -> Refl
    FSInfty -> case posOneIgnoreSList args s xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneIgnoreSList args s xs of Refl -> Refl
posOneIgnoreS args s (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> case posOneIgnoreSList args s xs of Refl -> Refl
    FSInfty -> case posOneIgnoreSList args s xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneIgnoreSList args s xs of Refl -> Refl

-- | Pointwise 'posOneIgnoreS'.
posOneIgnoreSList ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    PosSTys sig d (Succ Zero) arity fs ->
    instSTysParams (Succ Zero) args s fs :~: instSTysParams (Succ Zero) args (EFin Size0) fs
posOneIgnoreSList _ _ PSTsNil = Refl
posOneIgnoreSList args s (PSTsCons f fs) = case posOneIgnoreS args s f of
    Refl -> case posOneIgnoreSList args s fs of Refl -> Refl

-- | Helper: 'instSTyParams (Succ Zero)' ignores outer @s@ on existential 'MuFieldOk'.
muFieldIgnoreS ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    MuFieldOk sig d arity True f ->
    instSTyParams (Succ Zero) (shiftSTysSize Zero args) s f :~: SubstPayloadUnder1 args f
muFieldIgnoreS args s _ (MFBaseEx _ pf) = posOneIgnoreS (shiftSTysSize Zero args) s pf
muFieldIgnoreS args s eqLen MFSelf =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) s eqLen of
            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen of Refl -> Refl
muFieldIgnoreS args s eqLen (MFListSelf fs pin) = case fs of
    FSZero -> case muFieldIgnoreS args s eqLen pin of Refl -> Refl
    FSInfty -> case muFieldIgnoreS args s eqLen pin of Refl -> Refl
    FSVar (LESucc LEZero) -> case muFieldIgnoreS args s eqLen pin of Refl -> Refl
muFieldIgnoreS args s eqLen (MFProd pa pb) = case muFieldIgnoreS args s eqLen pa of
    Refl -> case muFieldIgnoreS args s eqLen pb of Refl -> Refl
muFieldIgnoreS args s eqLen (MFArr pa pb) = case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) s pa of
    Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
        Refl -> case muFieldIgnoreS args s eqLen pb of Refl -> Refl

-- | Helper: @substSTySize Zero (SVar Zero) (SubstPayloadUnder1 (shiftSTysSize Zero args) f) :~: SubstPayloadUnder1 args f@ on 'PosSTy'.
posOneConAltEq ::
    foreach (args :: List STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    substSTySize Zero (SVar Zero) (SubstPayloadUnder1 (shiftSTysSize Zero args) f) :~: SubstPayloadUnder1 args f
posOneConAltEq args (PSTVar x) = goNth args x
  where
    goNth :: foreach (as :: List STy) -> LTNat v ar -> substSTySize Zero (SVar Zero) (nthSTy (shiftSTysSize Zero (shiftSTysSize Zero as)) v) :~: nthSTy (shiftSTysSize Zero as) v
    goNth [] _ = Refl
    goNth (a : _) (LESucc LEZero) = substShiftSTySize Zero (SVar Zero) (shiftSTySize Zero a)
    goNth (_ : as) (LESucc (LESucc lt)) = goNth as (LESucc lt)
posOneConAltEq _ PSTUnit = Refl
posOneConAltEq _ PSTBool = Refl
posOneConAltEq _ PSTNat = Refl
posOneConAltEq args (PSTProd a b) = case posOneConAltEq args a of
    Refl -> case posOneConAltEq args b of Refl -> Refl
posOneConAltEq args (PSTArr a b) =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (EFin Size0) a of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) a of
            Refl -> case posZeroSubstSize Zero (SVar Zero) a of
                Refl -> case posOneConAltEq args b of Refl -> Refl
posOneConAltEq args (PSTList fs a) = case fs of
    FSZero -> case posOneConAltEq args a of Refl -> Refl
    FSInfty -> case posOneConAltEq args a of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneConAltEq args a of Refl -> Refl
posOneConAltEq args (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> case posOneConAltEqList args xs of Refl -> Refl
    FSInfty -> case posOneConAltEqList args xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneConAltEqList args xs of Refl -> Refl
posOneConAltEq args (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> case posOneConAltEqList args xs of Refl -> Refl
    FSInfty -> case posOneConAltEqList args xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneConAltEqList args xs of Refl -> Refl

-- | Pointwise 'posOneConAltEq'.
posOneConAltEqList ::
    foreach (args :: List STy) ->
    PosSTys sig d (Succ Zero) arity fs ->
    substSTysSize Zero (SVar Zero) (instSTysParams (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (EFin Size0) fs)
        :~: instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) fs
posOneConAltEqList _ PSTsNil = Refl
posOneConAltEqList args (PSTsCons f fs) = case posOneConAltEq args f of
    Refl -> case posOneConAltEqList args fs of Refl -> Refl

-- | Helper: @substSTySize Zero (SVar Zero) (SubstPayloadUnder1 (shiftSTysSize Zero args) f) :~: SubstPayloadUnder1 args f@ on 'MuFieldOk'.
muFieldConAltEq ::
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    MuFieldOk sig d arity True f ->
    substSTySize Zero (SVar Zero) (SubstPayloadUnder1 (shiftSTysSize Zero args) f) :~: SubstPayloadUnder1 args f
muFieldConAltEq args _ (MFBaseEx _ pf) = posOneConAltEq args pf
muFieldConAltEq args eqLen MFSelf =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case lenShiftSTysSizeRaw Zero (shiftSTysSize Zero args) of
            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (EFin Size0) eqLen of
                Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen of
                    Refl -> case substShiftSTysSize Zero (SVar Zero) (shiftSTysSize Zero args) of Refl -> Refl
muFieldConAltEq args eqLen (MFListSelf fs pin) = case fs of
    FSZero -> case muFieldConAltEq args eqLen pin of Refl -> Refl
    FSInfty -> case muFieldConAltEq args eqLen pin of Refl -> Refl
    FSVar (LESucc LEZero) -> case muFieldConAltEq args eqLen pin of Refl -> Refl
muFieldConAltEq args eqLen (MFProd pa pb) = case muFieldConAltEq args eqLen pa of
    Refl -> case muFieldConAltEq args eqLen pb of Refl -> Refl
muFieldConAltEq args eqLen (MFArr pa pb) =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (EFin Size0) pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
            Refl -> case posZeroSubstSize Zero (SVar Zero) pa of
                Refl -> case muFieldConAltEq args eqLen pb of Refl -> Refl

-- | Recover the retained left index @x@ from a strict order proof @LTNat x y@.
ltLeftNat :: LTNat x y -> Is x
ltLeftNat (LESucc LEZero) = Is Zero
ltLeftNat (LESucc lt@(LESucc _)) = case ltLeftNat lt of Is m -> Is (Succ m)

{- | Finite instantiation equation for depth-1 'PosSTy' in 'STNu':
@instSTyParams Zero args (EFin i) f :~: substSTySize Zero i (SubstPayloadUnder1 args f)@.
-}
posOneFinInstEq ::
    foreach (args :: List STy) (i :: SizeExpr) ->
    lenSTys args :~: arity ->
    PosSTy sig d (Succ Zero) arity f ->
    instSTyParams Zero args (EFin i) f :~: substSTySize Zero i (SubstPayloadUnder1 args f)
posOneFinInstEq args i eqLen (PSTVar lt) =
    case ltLeftNat lt of
        Is x -> case nthShiftSTysSize Zero args lt eqLen of
            Refl -> case substShiftSTySize Zero i (nthSTy args x) of Refl -> Refl
posOneFinInstEq _ _ _ PSTUnit = Refl
posOneFinInstEq _ _ _ PSTBool = Refl
posOneFinInstEq _ _ _ PSTNat = Refl
posOneFinInstEq args i eqLen (PSTProd a b) = case posOneFinInstEq args i eqLen a of
    Refl -> case posOneFinInstEq args i eqLen b of Refl -> Refl
posOneFinInstEq args i eqLen (PSTArr a b) =
    case posZeroNoArgs Zero args (EFin i) a of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) a of
            Refl -> case posZeroSubstSize Zero i a of
                Refl -> case posOneFinInstEq args i eqLen b of Refl -> Refl
posOneFinInstEq args i eqLen (PSTList fs a) = case fs of
    FSZero -> case posOneFinInstEq args i eqLen a of Refl -> Refl
    FSInfty -> case posOneFinInstEq args i eqLen a of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneFinInstEq args i eqLen a of Refl -> Refl
posOneFinInstEq args i eqLen (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
    FSInfty -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
posOneFinInstEq args i eqLen (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
    FSInfty -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl

-- | Pointwise 'posOneFinInstEq'.
posOneFinInstEqList ::
    foreach (args :: List STy) (i :: SizeExpr) ->
    lenSTys args :~: arity ->
    PosSTys sig d (Succ Zero) arity fs ->
    instSTysParams Zero args (EFin i) fs :~: substSTysSize Zero i (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) fs)
posOneFinInstEqList _ _ _ PSTsNil = Refl
posOneFinInstEqList args i eqLen (PSTsCons f fs) = case posOneFinInstEq args i eqLen f of
    Refl -> case posOneFinInstEqList args i eqLen fs of Refl -> Refl

-- | Well-formedness of 'SubstPayloadUnder1 args f' for 'MuFieldOk'.
wfMuField ::
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    MuFieldOk sig d arity True f ->
    WfSTy sig Zero SL0 (SubstPayloadUnder1 args f)
wfMuField args eqLen was _ (MFBaseEx _ pf) =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> wfInstPosSTy (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pf
wfMuField args eqLen was ld MFSelf =
    case lenShiftSTysSizeWf Zero was of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen of
            Refl -> WfSTMu ld eqLen (wfShiftSTysSize Zero was)
wfMuField args eqLen was ld (MFListSelf _ pin) = WfSTList (wfMuField args eqLen was ld pin)
wfMuField args eqLen was ld (MFProd pa pb) = WfSTProd (wfMuField args eqLen was ld pa) (wfMuField args eqLen was ld pb)
wfMuField args eqLen was ld (MFArr pa pb) =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
        Refl -> case posZeroNoArgs Zero [] (EFin Size0) pa of
            Refl -> WfSTArr (wfInstPosSTy Zero [] (EFin Size0) Refl WfSTysNil pa) (wfMuField args eqLen was ld pb)

--------------------------------------------------------------------------------
-- Lookup bridges between constructor specs and compiled Bin/Code tables
--------------------------------------------------------------------------------

-- | Result of projecting a constructor 'Lookup' to a 'LookupPath' for inductive declarations.
data LookupConPathMu (sig :: SSig) (d :: Nat) (args :: List STy) (cons :: List SConSpec) (c :: Nat) (base :: BinPath) (hasEx :: Bool) (fs :: List STy) (root :: Bin (SizeEnv -> SExpr -> Type)) where
    MkLookupConPathMu ::
        forall sig d args cons c base hasEx fs root p.
        LookupPath (muConsCodes d cons) c base p (hasEx, muFieldsCodes d hasEx fs) ->
        BinSub root p :~: Red0Bin sig (muFieldsTree d hasEx args fs) ->
        LookupConPathMu sig d args cons c base hasEx fs root

-- | Project a constructor 'Lookup' to a 'LookupPath' for inductive declarations.
lookupConToPathMu ::
    forall sig d args root base cons c hasEx fs.
    Lookup cons c (MkSCon hasEx fs) ->
    BinSub root base :~: Red0Bin sig (muConsTree d args cons) ->
    LookupConPathMu sig d args cons c base hasEx fs root
lookupConToPathMu LHere Refl = MkLookupConPathMu LPHere Refl
lookupConToPathMu (LThere l) Refl = case lookupConToPathMu @sig @d @args @root @(BPR base) l Refl of
    MkLookupConPathMu lp eqSub -> MkLookupConPathMu (LPThere lp) eqSub

-- | Result of inverting 'LookupPath' on an inductive declaration.
data LookupPathConMu (sig :: SSig) (d :: Nat) (args :: List STy) (cons :: List SConSpec) (c :: Nat) (p :: BinPath) (hasEx :: Bool) (codes :: List MuCode) (root :: Bin (SizeEnv -> SExpr -> Type)) where
    MkLookupPathConMu ::
        forall sig d args cons c p hasEx codes root.
        foreach (fs :: List STy) ->
        Lookup cons c (MkSCon hasEx fs) ->
        BinSub root p :~: Red0Bin sig (muFieldsTree d hasEx args fs) ->
        codes :~: muFieldsCodes d hasEx fs ->
        LookupPathConMu sig d args cons c p hasEx codes root

-- | Invert 'LookupPath' on an inductive declaration back to constructor 'Lookup'.
lookupPathToConMu ::
    forall sig d args root base cons c p hasEx codes.
    foreach (cons :: List SConSpec) ->
    LookupPath (muConsCodes d cons) c base p (hasEx, codes) ->
    BinSub root base :~: Red0Bin sig (muConsTree d args cons) ->
    LookupPathConMu sig d args cons c p hasEx codes root
lookupPathToConMu (MkSCon _ fs : _) LPHere Refl = MkLookupPathConMu fs LHere Refl Refl
lookupPathToConMu (_ : cons) (LPThere l) Refl = case lookupPathToConMu @sig @d @args @root @(BPR base) cons l Refl of
    MkLookupPathConMu fs lc eqSub eqCodes -> MkLookupPathConMu fs (LThere lc) eqSub eqCodes

-- | Result of projecting a constructor 'Lookup' to a 'LookupPath' for coinductive declarations.
data LookupConPathNu (sig :: SSig) (args :: List STy) (cons :: List SConSpec) (c :: Nat) (base :: BinPath) (fs :: List STy) (root :: Bin (SizeEnv -> SExpr -> Type)) where
    MkLookupConPathNu ::
        forall sig args cons c base fs root p.
        LookupPath (nuConsCodes cons) c base p (nuFieldsCodes fs) ->
        BinSub root p :~: Red0Bin sig (nuFieldsTree args fs) ->
        LookupConPathNu sig args cons c base fs root

-- | Project a constructor 'Lookup' to a 'LookupPath' for coinductive declarations.
lookupConToPathNu ::
    forall sig args root base cons c fs.
    Lookup cons c (MkSCon False fs) ->
    BinSub root base :~: Red0Bin sig (nuConsTree args cons) ->
    LookupConPathNu sig args cons c base fs root
lookupConToPathNu LHere Refl = MkLookupConPathNu LPHere Refl
lookupConToPathNu (LThere l) Refl = case lookupConToPathNu @sig @args @root @(BPR base) l Refl of
    MkLookupConPathNu lp eqSub -> MkLookupConPathNu (LPThere lp) eqSub

-- | Result of inverting 'LookupPath' on a coinductive declaration.
data LookupPathConNu (sig :: SSig) (args :: List STy) (cons :: List SConSpec) (c :: Nat) (p :: BinPath) (codes :: List NuCode) (root :: Bin (SizeEnv -> SExpr -> Type)) where
    MkLookupPathConNu ::
        forall sig args cons c p codes root.
        foreach (fs :: List STy) ->
        Lookup cons c (MkSCon False fs) ->
        BinSub root p :~: Red0Bin sig (nuFieldsTree args fs) ->
        codes :~: nuFieldsCodes fs ->
        LookupPathConNu sig args cons c p codes root

-- | Invert 'LookupPath' on a coinductive declaration back to constructor 'Lookup'.
lookupPathToConNu ::
    forall sig args root base d arity cons c p codes.
    foreach (cons :: List SConSpec) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    LookupPath (nuConsCodes cons) c base p codes ->
    BinSub root base :~: Red0Bin sig (nuConsTree args cons) ->
    LookupPathConNu sig args cons c p codes root
lookupPathToConNu (MkSCon True _ : _) (WfSConsCons wfc _) LPHere _ = case wfc of {}
lookupPathToConNu (MkSCon False fs : _) (WfSConsCons (WfSNuCon _) _) LPHere Refl = MkLookupPathConNu fs LHere Refl Refl
lookupPathToConNu (_ : cons) (WfSConsCons _ rest) (LPThere l) Refl = case lookupPathToConNu @sig @args @root @(BPR base) cons rest l Refl of
    MkLookupPathConNu fs lc eqSub eqCodes -> MkLookupPathConNu fs (LThere lc) eqSub eqCodes

-- | Look up constructor well-formedness inside 'WfSCons'.
lookupWfSCon :: Lookup cons c con -> WfSCons sig kind d arity cons -> WfSCon sig kind d arity con
lookupWfSCon LHere (WfSConsCons w _) = w
lookupWfSCon (LThere l) (WfSConsCons _ rest) = lookupWfSCon l rest

--------------------------------------------------------------------------------
-- Fold / unfold between Red0 and MuVal / NuVal
--------------------------------------------------------------------------------

-- | Fold one existential inductive field into 'InterpMu' at path @p@.
toInterpMuEx ::
    forall p arity cons e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (d :: Nat) (args :: List STy) ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (n :: Nat) (m :: Nat) (rho :: SizeEnv) (f :: STy) ->
    LTNat m n ->
    MuFieldOk sig d arity True f ->
    BinSub (Red0Bin sig (MuDeclTree sig d args)) p :~: Red0Bin sig (muFieldTree d True args f) ->
    Red0 sig (SubstPayloadUnder1 args f) (m : rho) e ->
    InterpMu
        (Red0Bin sig (MuDeclTree sig d args))
        d
        (MuDeclCodes sig d)
        n
        m
        p
        (muFieldCode d True f)
        rho
        e

-- | Recursive branch of 'toInterpMuEx' when @mentionsDecl d f :~: True@.
toInterpMuExTrue ::
    forall p arity cons e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (d :: Nat) (args :: List STy) ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (n :: Nat) (m :: Nat) (rho :: SizeEnv) (f :: STy) ->
    LTNat m n ->
    MuFieldOk sig d arity True f ->
    mentionsDecl d f :~: True ->
    BinSub (Red0Bin sig (MuDeclTree sig d args)) p :~: Red0Bin sig (muFieldTreeIf True d args f) ->
    Red0 sig (SubstPayloadUnder1 args f) (m : rho) e ->
    InterpMu
        (Red0Bin sig (MuDeclTree sig d args))
        d
        (MuDeclCodes sig d)
        n
        m
        p
        (muFieldCodeIf True d f)
        rho
        e
toInterpMuExTrue _ _ _ _ _ _ _ _ _ _ _ _ (MFBaseEx _ pf) eqT _ _ =
    case posNoSelf pf of Refl -> case eqT of {}
toInterpMuExTrue sig ws d args ld eqLen was _ m rho _ lt MFSelf _ _ r =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen of
            Refl -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        MkMuVal (MuFin mv) ->
                            IMSelf
                                lt
                                ( mapMuValFin
                                    ( muDeclEnvMap
                                        sig
                                        ws
                                        (lenSSig sig)
                                        d
                                        (ltToLe (lookupLtLen ld))
                                        (shiftSTysSize Zero args)
                                        args
                                        eqLen
                                        (m : rho)
                                        rho
                                        (red0ShiftBwdPayload sig ws args was Zero m rho)
                                        (lookupDeclCons sig d)
                                        wfCons
                                    )
                                    (leRefl m)
                                    mv
                                )
toInterpMuExTrue sig ws d args ld eqLen was n m rho (STList s inner) lt (MFListSelf fs pin) _ Refl r =
    case instExtParamFieldOne fs of
        Refl -> case evalShiftNFieldSize1 [] m rho s fs of
            Refl -> case r of
                MkSListVal sl ->
                    IMList
                        ( mapSListOrd
                            (evalFieldSize1 m s)
                            (natInfLERefl (evalFieldSize1 m s))
                            (\rx -> toInterpMuEx @p sig ws d args ld eqLen was n m rho inner lt pin Refl rx)
                            sl
                        )
toInterpMuExTrue sig ws d args ld eqLen was n m rho (STProd a b) lt (MFProd pa pb) _ Refl r =
    IMProd
        ( mapRedProd
            (\rx -> toInterpMuEx @(BPL p) sig ws d args ld eqLen was n m rho a lt pa Refl rx)
            (\rx -> toInterpMuEx @(BPR p) sig ws d args ld eqLen was n m rho b lt pb Refl rx)
            r
        )
toInterpMuExTrue sig ws d args ld eqLen was n m rho (STArr a b) lt (MFArr pa pb) _ Refl r =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
        Refl -> case r of
            MkRedArr norm fn ->
                IMArr
                    norm
                    ( \x rx ->
                        toInterpMuEx
                            @(BPR p)
                            sig
                            ws
                            d
                            args
                            ld
                            eqLen
                            was
                            n
                            m
                            rho
                            b
                            lt
                            pb
                            Refl
                            (fn x (posZeroEnvIndep sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) a pa rho (m : rho) rx))
                    )

toInterpMuEx sig ws d args ld eqLen was n m rho f lt mf eqP r =
    inspectBool
        (mentionsDecl d f)
        (\eqF -> case eqF of Refl -> case eqP of Refl -> IMBaseEx r)
        (\eqT -> case eqT of Refl -> toInterpMuExTrue @p sig ws d args ld eqLen was n m rho f lt mf eqT eqP r)

-- | Recursive branch of 'fromInterpMuEx' when @mentionsDecl d f :~: True@.
fromInterpMuExTrue ::
    forall p arity cons e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (d :: Nat) (args :: List STy) ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (n :: Nat) (m :: Nat) (rho :: SizeEnv) (f :: STy) ->
    MuFieldOk sig d arity True f ->
    mentionsDecl d f :~: True ->
    BinSub (Red0Bin sig (MuDeclTree sig d args)) p :~: Red0Bin sig (muFieldTreeIf True d args f) ->
    InterpMu
        (Red0Bin sig (MuDeclTree sig d args))
        d
        (MuDeclCodes sig d)
        n
        m
        p
        (muFieldCodeIf True d f)
        rho
        e ->
    Red0 sig (SubstPayloadUnder1 args f) (m : rho) e
fromInterpMuExTrue _ _ _ _ _ _ _ _ _ _ _ (MFBaseEx _ pf) eqT _ _ =
    case posNoSelf pf of Refl -> case eqT of {}
fromInterpMuExTrue sig ws d args ld eqLen was _ m rho _ MFSelf _ _ r =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen of
            Refl -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        IMSelf _ mv ->
                            MkMuVal
                                ( MuFin
                                    ( mapMuValFin
                                        ( muDeclEnvMap
                                            sig
                                            ws
                                            (lenSSig sig)
                                            d
                                            (ltToLe (lookupLtLen ld))
                                            args
                                            (shiftSTysSize Zero args)
                                            eqLen
                                            rho
                                            (m : rho)
                                            (red0ShiftFwdPayload sig ws args was Zero m rho)
                                            (lookupDeclCons sig d)
                                            wfCons
                                        )
                                        (leRefl m)
                                        mv
                                    )
                                )
fromInterpMuExTrue sig ws d args ld eqLen was n m rho (STList s inner) (MFListSelf fs pin) _ Refl r =
    case instExtParamFieldOne fs of
        Refl -> case evalShiftNFieldSize1 [] m rho s fs of
            Refl -> case r of
                IMList sl ->
                    MkSListVal
                        ( mapSListOrd
                            (evalFieldSize1 m s)
                            (natInfLERefl (evalFieldSize1 m s))
                            (\rx -> fromInterpMuEx @p sig ws d args ld eqLen was n m rho inner pin Refl rx)
                            sl
                        )
fromInterpMuExTrue sig ws d args ld eqLen was n m rho (STProd a b) (MFProd pa pb) _ Refl (IMProd rp) =
    mapRedProd
        (\rx -> fromInterpMuEx @(BPL p) sig ws d args ld eqLen was n m rho a pa Refl rx)
        (\rx -> fromInterpMuEx @(BPR p) sig ws d args ld eqLen was n m rho b pb Refl rx)
        rp
fromInterpMuExTrue sig ws d args ld eqLen was n m rho (STArr a b) (MFArr pa pb) _ Refl r =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
        Refl -> case r of
            IMArr norm fn ->
                MkRedArr
                    norm
                    ( \x rx ->
                        fromInterpMuEx
                            @(BPR p)
                            sig
                            ws
                            d
                            args
                            ld
                            eqLen
                            was
                            n
                            m
                            rho
                            b
                            pb
                            Refl
                            (fn x (posZeroEnvIndep sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) a pa (m : rho) rho rx))
                    )

-- | Unfold one existential inductive field out of 'InterpMu' at path @p@.
fromInterpMuEx ::
    forall p arity cons e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (d :: Nat) (args :: List STy) ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (n :: Nat) (m :: Nat) (rho :: SizeEnv) (f :: STy) ->
    MuFieldOk sig d arity True f ->
    BinSub (Red0Bin sig (MuDeclTree sig d args)) p :~: Red0Bin sig (muFieldTree d True args f) ->
    InterpMu
        (Red0Bin sig (MuDeclTree sig d args))
        d
        (MuDeclCodes sig d)
        n
        m
        p
        (muFieldCode d True f)
        rho
        e ->
    Red0 sig (SubstPayloadUnder1 args f) (m : rho) e
fromInterpMuEx sig ws d args ld eqLen was n m rho f mf eqP r =
    inspectBool
        (mentionsDecl d f)
        (\eqF -> case eqF of Refl -> case eqP of Refl -> case r of IMBaseEx r0 -> r0)
        (\eqT -> case eqT of Refl -> fromInterpMuExTrue @p sig ws d args ld eqLen was n m rho f mf eqT eqP r)

-- | Fold one coinductive field at finite size @s = EFin i@ into 'InterpNu' at path @p@.
toInterpNuFin ::
    forall p arity cons e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (d :: Nat) (args :: List STy) (i :: SizeExpr) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (rho :: SizeEnv) (f :: STy) ->
    NuFieldOk sig d arity f ->
    BinSub (Red0Bin sig (NuDeclTree sig d args)) p :~: Red0Bin sig (nuFieldTree args f) ->
    Red0 sig (instSTyParams Zero args (EFin i) f) rho e ->
    InterpNu
        (Red0Bin sig (NuDeclTree sig d args))
        d
        (NuDeclCodes sig d)
        (evalSize rho i)
        p
        (nuFieldCode f)
        rho
        e
toInterpNuFin sig ws _ args i _ eqLen was rho f (NFBase _ pf) eqP r =
    case posNoDelayed @args pf of
        Refl -> case posNoDelayedCode pf of
            Refl -> case eqP of
                Refl -> case posOneFinInstEq args i eqLen pf of
                    Refl -> case lenShiftSTysSizeRaw Zero args of
                        Refl ->
                            let wf1 = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pf
                             in INBase (red0SubstBwd sig ws (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f) wf1 Zero i rho r)
toInterpNuFin sig ws d args i ld eqLen was rho _ NFDelaySelf _ r =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero (EFin i)) eqLen of
            Refl -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        MkRedDelay norm fn ->
                            INDelaySelf
                                norm
                                ( \m lt -> case fn m (NatInfLTFin lt) of
                                    MkNuVal (NuFin nv) ->
                                        let pr = red0ShiftBwdPayload sig ws args was Zero m rho
                                            rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) (shiftSTysSize Zero args) args eqLen (m : rho) rho pr (lookupDeclCons sig d) wfCons
                                         in mapNuValFinEqBound m m (leRefl m) rel nv
                                )
toInterpNuFin sig ws d args i ld eqLen was rho (STDelayed _ (STArr a _)) (NFDelayArr pa) Refl r =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero (EFin i)) pa of
            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero (EFin i)) eqLen of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case r of
                            MkRedDelay norm fn ->
                                INDelayArr
                                    norm
                                    ( \m lt -> case fn m (NatInfLTFin lt) of
                                        MkRedArr normF fnArr ->
                                            MkRedArr
                                                normF
                                                ( \x rx -> case fnArr x (posZeroEnvIndep sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) a pa rho (m : rho) rx) of
                                                    MkNuVal (NuFin nv) ->
                                                        let pr = red0ShiftBwdPayload sig ws args was Zero m rho
                                                            rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) (shiftSTysSize Zero args) args eqLen (m : rho) rho pr (lookupDeclCons sig d) wfCons
                                                         in mapNuValFinEqBound m m (leRefl m) rel nv
                                                )
                                    )

-- | Fold one coinductive field at limit size @s = EInfty@ into 'InterpNu' at path @p@ for any finite @n@.
toInterpNuInfty ::
    forall p arity cons e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (d :: Nat) (args :: List STy) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (n :: Nat) (rho :: SizeEnv) (f :: STy) ->
    NuFieldOk sig d arity f ->
    BinSub (Red0Bin sig (NuDeclTree sig d args)) p :~: Red0Bin sig (nuFieldTree args f) ->
    Red0 sig (instSTyParams Zero args EInfty f) rho e ->
    InterpNu
        (Red0Bin sig (NuDeclTree sig d args))
        d
        (NuDeclCodes sig d)
        n
        p
        (nuFieldCode f)
        rho
        e
toInterpNuInfty sig ws d args ld eqLen was n rho f (NFBase eqC pf) eqP r =
    case posNoDelayed @args pf of
        Refl -> case posNoDelayedCode pf of
            Refl -> case eqP of
                Refl -> INBase (posContraFromInfty sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) args eqLen was f pf eqC n rho r)
toInterpNuInfty sig ws d args ld eqLen was _ rho _ NFDelaySelf _ r =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) EInfty eqLen of
            Refl -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        MkRedDelay norm fn ->
                            INDelaySelf
                                norm
                                ( \m _ -> case fn m NatInfLTInfty of
                                    MkNuVal (NuFin nv) ->
                                        let pr = red0ShiftBwdPayload sig ws args was Zero m rho
                                            rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) (shiftSTysSize Zero args) args eqLen (m : rho) rho pr (lookupDeclCons sig d) wfCons
                                         in mapNuValFinEqBound m m (leRefl m) rel nv
                                )
toInterpNuInfty sig ws d args ld eqLen was _ rho (STDelayed _ (STArr a _)) (NFDelayArr pa) Refl r =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) EInfty pa of
            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) EInfty eqLen of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case r of
                            MkRedDelay norm fn ->
                                INDelayArr
                                    norm
                                    ( \m _ -> case fn m NatInfLTInfty of
                                        MkRedArr normF fnArr ->
                                            MkRedArr
                                                normF
                                                ( \x rx -> case fnArr x (posZeroEnvIndep sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) a pa rho (m : rho) rx) of
                                                    MkNuVal (NuFin nv) ->
                                                        let pr = red0ShiftBwdPayload sig ws args was Zero m rho
                                                            rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) (shiftSTysSize Zero args) args eqLen (m : rho) rho pr (lookupDeclCons sig d) wfCons
                                                         in mapNuValFinEqBound m m (leRefl m) rel nv
                                                )
                                    )

-- | Unfold one coinductive field at finite size @s = EFin i@ out of 'InterpNu' at path @p@.
fromInterpNuFin ::
    forall p arity cons e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (d :: Nat) (args :: List STy) (i :: SizeExpr) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (rho :: SizeEnv) (f :: STy) ->
    NuFieldOk sig d arity f ->
    BinSub (Red0Bin sig (NuDeclTree sig d args)) p :~: Red0Bin sig (nuFieldTree args f) ->
    InterpNu
        (Red0Bin sig (NuDeclTree sig d args))
        d
        (NuDeclCodes sig d)
        (evalSize rho i)
        p
        (nuFieldCode f)
        rho
        e ->
    Red0 sig (instSTyParams Zero args (EFin i) f) rho e
fromInterpNuFin sig ws _ args i _ eqLen was rho f (NFBase _ pf) eqP r =
    case posNoDelayed @args pf of
        Refl -> case posNoDelayedCode pf of
            Refl -> case eqP of
                Refl -> case posOneFinInstEq args i eqLen pf of
                    Refl -> case lenShiftSTysSizeRaw Zero args of
                        Refl -> case r of
                            INBase r0 ->
                                let wf1 = wfInstPosSTy (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pf
                                 in red0SubstFwd sig ws (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f) wf1 Zero i rho r0
fromInterpNuFin sig ws d args i ld eqLen was rho _ NFDelaySelf _ r =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero (EFin i)) eqLen of
            Refl -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case r of
                        INDelaySelf norm fn ->
                            MkRedDelay
                                norm
                                ( \m (NatInfLTFin lt) ->
                                    let pr = red0ShiftFwdPayload sig ws args was Zero m rho
                                        rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) args (shiftSTysSize Zero args) eqLen rho (m : rho) pr (lookupDeclCons sig d) wfCons
                                     in MkNuVal (NuFin (mapNuValFinEqBound m m (leRefl m) rel (fn m lt)))
                                )
fromInterpNuFin sig ws d args i ld eqLen was rho (STDelayed _ (STArr a _)) (NFDelayArr pa) Refl r =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero (EFin i)) pa of
            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero (EFin i)) eqLen of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case r of
                            INDelayArr norm fn ->
                                MkRedDelay
                                    norm
                                    ( \m (NatInfLTFin lt) -> case fn m lt of
                                        MkRedArr normF fnArr ->
                                            MkRedArr
                                                normF
                                                ( \x rx ->
                                                    let pr = red0ShiftFwdPayload sig ws args was Zero m rho
                                                        rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) args (shiftSTysSize Zero args) eqLen rho (m : rho) pr (lookupDeclCons sig d) wfCons
                                                     in MkNuVal
                                                            ( NuFin
                                                                ( mapNuValFinEqBound
                                                                    m
                                                                    m
                                                                    (leRefl m)
                                                                    rel
                                                                    (fnArr x (posZeroEnvIndep sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) a pa (m : rho) rho rx))
                                                                )
                                                            )
                                                )
                                    )

-- | Unfold one coinductive field at limit size @s = EInfty@ out of a family of 'InterpNu's at path @p@ (using Abel LMCS 2008 'posContraToInfty').
fromInterpNuInfty ::
    forall p arity cons e.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (d :: Nat) (args :: List STy) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (rho :: SizeEnv) (f :: STy) ->
    NuFieldOk sig d arity f ->
    BinSub (Red0Bin sig (NuDeclTree sig d args)) p :~: Red0Bin sig (nuFieldTree args f) ->
    ( foreach (n :: Nat) ->
      InterpNu
        (Red0Bin sig (NuDeclTree sig d args))
        d
        (NuDeclCodes sig d)
        n
        p
        (nuFieldCode f)
        rho
        e
    ) ->
    Red0 sig (instSTyParams Zero args EInfty f) rho e
fromInterpNuInfty sig ws d args ld eqLen was rho f (NFBase eqC pf) eqP fnAll =
    case posNoDelayed @args pf of
        Refl -> case posNoDelayedCode pf of
            Refl -> case eqP of
                Refl ->
                    posContraToInfty
                        sig
                        ws
                        (lenSSig sig)
                        d
                        (ltToLe (lookupLtLen ld))
                        args
                        eqLen
                        was
                        f
                        pf
                        eqC
                        rho
                        (\n -> case fnAll n of INBase r -> r)
fromInterpNuInfty sig ws d args ld eqLen was rho _ NFDelaySelf _ fnAll =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) EInfty eqLen of
            Refl -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case fnAll Zero of
                        INDelaySelf norm _ ->
                            MkRedDelay
                                norm
                                ( \m _ -> case fnAll (Succ m) of
                                    INDelaySelf _ fn ->
                                        let pr = red0ShiftFwdPayload sig ws args was Zero m rho
                                            rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) args (shiftSTysSize Zero args) eqLen rho (m : rho) pr (lookupDeclCons sig d) wfCons
                                         in MkNuVal (NuFin (mapNuValFinEqBound m m (leRefl m) rel (fn m (leRefl (Succ m)))))
                                )
fromInterpNuInfty sig ws d args ld eqLen was rho (STDelayed _ (STArr a _)) (NFDelayArr pa) Refl fnAll =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) EInfty pa of
            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) EInfty eqLen of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case fnAll Zero of
                            INDelayArr norm _ ->
                                MkRedDelay
                                    norm
                                    ( \m _ -> case fnAll (Succ m) of
                                        INDelayArr _ fn -> case fn m (leRefl (Succ m)) of
                                            MkRedArr normF fnArr ->
                                                MkRedArr
                                                    normF
                                                    ( \x rx ->
                                                        let pr = red0ShiftFwdPayload sig ws args was Zero m rho
                                                            rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) args (shiftSTysSize Zero args) eqLen rho (m : rho) pr (lookupDeclCons sig d) wfCons
                                                         in MkNuVal
                                                                ( NuFin
                                                                    ( mapNuValFinEqBound
                                                                        m
                                                                        m
                                                                        (leRefl m)
                                                                        rel
                                                                        (fnArr x (posZeroEnvIndep sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) a pa (m : rho) rho rx))
                                                                    )
                                                                )
                                                    )
                                    )

--------------------------------------------------------------------------------
-- Strong induction on Nat, closing substitution, SEnv, and fundamental theorem
--------------------------------------------------------------------------------

-- | Strong well-founded induction on 'Nat' specialized directly to 'Red0' for 'STyFixSize'.
fixIndRed0 ::
    forall sig bodyTy' rho fixE.
    ( foreach (m :: Nat) ->
      (foreach (k :: Nat) -> LTNat k m -> Red0 sig bodyTy' (k : rho) (SESApp fixE)) ->
      Red0 sig bodyTy' (m : rho) (SESApp fixE)
    ) ->
    foreach (n :: Nat) ->
    Red0 sig bodyTy' (n : rho) (SESApp fixE)
fixIndRed0 step n = step n (go n)
  where
    go :: foreach (k :: Nat) (m :: Nat) -> LTNat m k -> Red0 sig bodyTy' (m : rho) (SESApp fixE)
    go Zero _ lt = case notLtZero lt of {}
    go (Succ k) m lt = step m (\m' lt' -> go k m' (ltLeTrans lt' (ltSuccToLe lt)))

-- | First-order parallel term substitution over 'SExpr'.
data SSub
    = SSubId
    | SSubCons SExpr SSub
    | SSubLift SSub
    deriving (Eq, Show)

-- | Helper evaluating 'SSubCons' at a de Bruijn index.
evalSSubCons :: SExpr -> SSub -> Nat -> SExpr
evalSSubCons e _ Zero = e
evalSSubCons _ s (Succ x) = evalSSub s x

-- | Helper evaluating 'SSubLift' at a de Bruijn index.
evalSSubLift :: SSub -> Nat -> SExpr
evalSSubLift _ Zero = SEVar Zero
evalSSubLift s (Succ x) = shiftSExpr Zero (evalSSub s x)

-- | Evaluate a parallel term substitution on variable @x@.
evalSSub :: SSub -> Nat -> SExpr
evalSSub SSubId x = SEVar x
evalSSub (SSubCons e s) x = evalSSubCons e s x
evalSSub (SSubLift s) x = evalSSubLift s x

-- | Lift a parallel term substitution under @c@ binders.
liftSSubN :: Nat -> SSub -> SSub
liftSSubN Zero s = s
liftSSubN (Succ c) s = SSubLift (liftSSubN c s)

-- | Shift an expression by @c@ term binders.
shiftSExprN :: Nat -> SExpr -> SExpr
shiftSExprN Zero e = e
shiftSExprN (Succ c) e = shiftSExpr Zero (shiftSExprN c e)

-- | Apply parallel term substitution @s@ to an 'SExpr'.
parSubstSExpr :: SSub -> SExpr -> SExpr
parSubstSExpr s (SEVar x) = evalSSub s x
parSubstSExpr _ SEUnit = SEUnit
parSubstSExpr _ (SEBool b) = SEBool b
parSubstSExpr s (SEIf e t f) = SEIf (parSubstSExpr s e) (parSubstSExpr s t) (parSubstSExpr s f)
parSubstSExpr _ SEZero = SEZero
parSubstSExpr s (SESucc e) = SESucc (parSubstSExpr s e)
parSubstSExpr s (SENatCase e z sc) = SENatCase (parSubstSExpr s e) (parSubstSExpr s z) (parSubstSExpr s sc)
parSubstSExpr s (SEPair a b) = SEPair (parSubstSExpr s a) (parSubstSExpr s b)
parSubstSExpr s (SEFst p) = SEFst (parSubstSExpr s p)
parSubstSExpr s (SESnd p) = SESnd (parSubstSExpr s p)
parSubstSExpr s (SELam b) = SELam (parSubstSExpr (SSubLift s) b)
parSubstSExpr s (SEApp f e) = SEApp (parSubstSExpr s f) (parSubstSExpr s e)
parSubstSExpr s (SELet e b) = SELet (parSubstSExpr s e) (parSubstSExpr (SSubLift s) b)
parSubstSExpr s (SESLam b) = SESLam (parSubstSExpr s b)
parSubstSExpr s (SESApp e) = SESApp (parSubstSExpr s e)
parSubstSExpr s (SELtLam b) = SELtLam (parSubstSExpr s b)
parSubstSExpr s (SELtApp e) = SELtApp (parSubstSExpr s e)
parSubstSExpr s (SELeLam b) = SELeLam (parSubstSExpr s b)
parSubstSExpr s (SELeApp e) = SELeApp (parSubstSExpr s e)
parSubstSExpr s (SEDelay b) = SEDelay (parSubstSExpr s b)
parSubstSExpr s (SEForce e) = SEForce (parSubstSExpr s e)
parSubstSExpr _ SENil = SENil
parSubstSExpr s (SECons x xs) = SECons (parSubstSExpr s x) (parSubstSExpr s xs)
parSubstSExpr s (SEListCase e n cs) = SEListCase (parSubstSExpr s e) (parSubstSExpr s n) (parSubstSExpr s cs)
parSubstSExpr s (SECon d c hasEx es) = SECon d c hasEx (parSubstSExprs s es)
parSubstSExpr s (SECase e alts) = SECase (parSubstSExpr s e) (parSubstSExprs s alts)
parSubstSExpr s (SECoerceSize e) = SECoerceSize (parSubstSExpr s e)
parSubstSExpr s (SECloseCo e) = SECloseCo (parSubstSExpr s e)
parSubstSExpr _ SEAbsurdSize = SEAbsurdSize
parSubstSExpr s (SEFixSize b) = SEFixSize (parSubstSExpr (SSubLift s) b)
parSubstSExpr s (SETLam b) = SETLam (parSubstSExpr s b)
parSubstSExpr s (SETApp e) = SETApp (parSubstSExpr s e)

-- | Pointwise 'parSubstSExpr'.
parSubstSExprs :: SSub -> List SExpr -> List SExpr
parSubstSExprs _ [] = []
parSubstSExprs s (e : es) = parSubstSExpr s e : parSubstSExprs s es

-- | Lifting 'SSubId' is pointwise identity on variables.
evalLiftId :: foreach (c :: Nat) (x :: Nat) -> evalSSub (liftSSubN c SSubId) x :~: SEVar x
evalLiftId Zero _ = Refl
evalLiftId (Succ _) Zero = Refl
evalLiftId (Succ c) (Succ x) = case evalLiftId c x of Refl -> Refl

-- | @parSubstSExpr (liftSSubN c SSubId) e :~: e@.
parSubstIdAt :: foreach (c :: Nat) (e :: SExpr) -> parSubstSExpr (liftSSubN c SSubId) e :~: e
parSubstIdAt c (SEVar x) = evalLiftId c x
parSubstIdAt _ SEUnit = Refl
parSubstIdAt _ (SEBool _) = Refl
parSubstIdAt c (SEIf e t f) = case parSubstIdAt c e of
    Refl -> case parSubstIdAt c t of
        Refl -> case parSubstIdAt c f of Refl -> Refl
parSubstIdAt _ SEZero = Refl
parSubstIdAt c (SESucc e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SENatCase e z sc) = case parSubstIdAt c e of
    Refl -> case parSubstIdAt c z of
        Refl -> case parSubstIdAt c sc of Refl -> Refl
parSubstIdAt c (SEPair a b) = case parSubstIdAt c a of
    Refl -> case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SEFst p) = case parSubstIdAt c p of Refl -> Refl
parSubstIdAt c (SESnd p) = case parSubstIdAt c p of Refl -> Refl
parSubstIdAt c (SELam b) = case parSubstIdAt (Succ c) b of Refl -> Refl
parSubstIdAt c (SEApp f e) = case parSubstIdAt c f of
    Refl -> case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SELet e b) = case parSubstIdAt c e of
    Refl -> case parSubstIdAt (Succ c) b of Refl -> Refl
parSubstIdAt c (SESLam b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SESApp e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SELtLam b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SELtApp e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SELeLam b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SELeApp e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SEDelay b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SEForce e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt _ SENil = Refl
parSubstIdAt c (SECons x xs) = case parSubstIdAt c x of
    Refl -> case parSubstIdAt c xs of Refl -> Refl
parSubstIdAt c (SEListCase e n cs) = case parSubstIdAt c e of
    Refl -> case parSubstIdAt c n of
        Refl -> case parSubstIdAt c cs of Refl -> Refl
parSubstIdAt c (SECon _ _ _ es) = case parSubstIdAts c es of Refl -> Refl
parSubstIdAt c (SECase e alts) = case parSubstIdAt c e of
    Refl -> case parSubstIdAts c alts of Refl -> Refl
parSubstIdAt c (SECoerceSize e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SECloseCo e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt _ SEAbsurdSize = Refl
parSubstIdAt c (SEFixSize b) = case parSubstIdAt (Succ c) b of Refl -> Refl
parSubstIdAt c (SETLam b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SETApp e) = case parSubstIdAt c e of Refl -> Refl

-- | Pointwise 'parSubstIdAt'.
parSubstIdAts :: foreach (c :: Nat) (es :: List SExpr) -> parSubstSExprs (liftSSubN c SSubId) es :~: es
parSubstIdAts _ [] = Refl
parSubstIdAts c (e : es) = case parSubstIdAt c e of
    Refl -> case parSubstIdAts c es of Refl -> Refl

-- | Shifting an expression commutes with itself at ordered cutoffs.
shiftShiftSExpr ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (e :: SExpr) ->
    shiftSExpr c1 (shiftSExpr c2 e) :~: shiftSExpr (Succ c2) (shiftSExpr c1 e)
shiftShiftSExpr c1 c2 le (SEVar x) = case dich c2 x of
    DichGt ltXC2 -> case shiftVarLt c2 x ltXC2 of
        Refl -> case dich c1 x of
            DichGt ltXC1 -> case shiftVarLt c1 x ltXC1 of
                Refl -> case shiftVarLt (Succ c2) x (leSuccR ltXC2) of Refl -> Refl
            DichLe leC1X -> case shiftVarGe c1 x leC1X of
                Refl -> case shiftVarLt (Succ c2) (Succ x) (LESucc ltXC2) of Refl -> Refl
    DichLe leC2X -> case shiftVarGe c2 x leC2X of
        Refl -> case shiftVarGe c1 (Succ x) (leTrans le (leSuccR leC2X)) of
            Refl -> case shiftVarGe c1 x (leTrans le leC2X) of
                Refl -> case shiftVarGe (Succ c2) (Succ x) (LESucc leC2X) of Refl -> Refl
shiftShiftSExpr _ _ _ SEUnit = Refl
shiftShiftSExpr _ _ _ (SEBool _) = Refl
shiftShiftSExpr c1 c2 le (SEIf e t f) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExpr c1 c2 le t of
        Refl -> case shiftShiftSExpr c1 c2 le f of Refl -> Refl
shiftShiftSExpr _ _ _ SEZero = Refl
shiftShiftSExpr c1 c2 le (SESucc e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SENatCase e z s) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExpr c1 c2 le z of
        Refl -> case shiftShiftSExpr c1 c2 le s of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEPair a b) = case shiftShiftSExpr c1 c2 le a of
    Refl -> case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEFst p) = case shiftShiftSExpr c1 c2 le p of Refl -> Refl
shiftShiftSExpr c1 c2 le (SESnd p) = case shiftShiftSExpr c1 c2 le p of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELam b) = case shiftShiftSExpr (Succ c1) (Succ c2) (LESucc le) b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEApp f e) = case shiftShiftSExpr c1 c2 le f of
    Refl -> case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELet e b) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExpr (Succ c1) (Succ c2) (LESucc le) b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SESLam b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SESApp e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELtLam b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELtApp e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELeLam b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELeApp e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEDelay b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEForce e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr _ _ _ SENil = Refl
shiftShiftSExpr c1 c2 le (SECons x xs) = case shiftShiftSExpr c1 c2 le x of
    Refl -> case shiftShiftSExpr c1 c2 le xs of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEListCase e n cs) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExpr c1 c2 le n of
        Refl -> case shiftShiftSExpr c1 c2 le cs of Refl -> Refl
shiftShiftSExpr c1 c2 le (SECon _ _ _ es) = case shiftShiftSExprs c1 c2 le es of Refl -> Refl
shiftShiftSExpr c1 c2 le (SECase e alts) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExprs c1 c2 le alts of Refl -> Refl
shiftShiftSExpr c1 c2 le (SECoerceSize e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SECloseCo e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr _ _ _ SEAbsurdSize = Refl
shiftShiftSExpr c1 c2 le (SEFixSize b) = case shiftShiftSExpr (Succ c1) (Succ c2) (LESucc le) b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SETLam b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SETApp e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl

-- | Pointwise 'shiftShiftSExpr'.
shiftShiftSExprs ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (es :: List SExpr) ->
    shiftSExprs c1 (shiftSExprs c2 es) :~: shiftSExprs (Succ c2) (shiftSExprs c1 es)
shiftShiftSExprs _ _ _ [] = Refl
shiftShiftSExprs c1 c2 le (e : es) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExprs c1 c2 le es of Refl -> Refl

-- | @substSExpr c s (shiftSExpr c e) :~: e@.
substShiftSExpr :: foreach (c :: Nat) (s :: SExpr) (e :: SExpr) -> substSExpr c s (shiftSExpr c e) :~: e
substShiftSExpr c s (SEVar x) = case thickShiftVar c x of Refl -> Refl
substShiftSExpr _ _ SEUnit = Refl
substShiftSExpr _ _ (SEBool _) = Refl
substShiftSExpr c s (SEIf e t f) = case substShiftSExpr c s e of
    Refl -> case substShiftSExpr c s t of
        Refl -> case substShiftSExpr c s f of Refl -> Refl
substShiftSExpr _ _ SEZero = Refl
substShiftSExpr c s (SESucc e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SENatCase e z sc) = case substShiftSExpr c s e of
    Refl -> case substShiftSExpr c s z of
        Refl -> case substShiftSExpr c s sc of Refl -> Refl
substShiftSExpr c s (SEPair a b) = case substShiftSExpr c s a of
    Refl -> case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SEFst p) = case substShiftSExpr c s p of Refl -> Refl
substShiftSExpr c s (SESnd p) = case substShiftSExpr c s p of Refl -> Refl
substShiftSExpr c s (SELam b) = case substShiftSExpr (Succ c) (shiftSExpr Zero s) b of Refl -> Refl
substShiftSExpr c s (SEApp f e) = case substShiftSExpr c s f of
    Refl -> case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SELet e b) = case substShiftSExpr c s e of
    Refl -> case substShiftSExpr (Succ c) (shiftSExpr Zero s) b of Refl -> Refl
substShiftSExpr c s (SESLam b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SESApp e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SELtLam b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SELtApp e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SELeLam b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SELeApp e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SEDelay b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SEForce e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr _ _ SENil = Refl
substShiftSExpr c s (SECons x xs) = case substShiftSExpr c s x of
    Refl -> case substShiftSExpr c s xs of Refl -> Refl
substShiftSExpr c s (SEListCase e n cs) = case substShiftSExpr c s e of
    Refl -> case substShiftSExpr c s n of
        Refl -> case substShiftSExpr c s cs of Refl -> Refl
substShiftSExpr c s (SECon _ _ _ es) = case substShiftSExprs c s es of Refl -> Refl
substShiftSExpr c s (SECase e alts) = case substShiftSExpr c s e of
    Refl -> case substShiftSExprs c s alts of Refl -> Refl
substShiftSExpr c s (SECoerceSize e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SECloseCo e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr _ _ SEAbsurdSize = Refl
substShiftSExpr c s (SEFixSize b) = case substShiftSExpr (Succ c) (shiftSExpr Zero s) b of Refl -> Refl
substShiftSExpr c s (SETLam b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SETApp e) = case substShiftSExpr c s e of Refl -> Refl

-- | Pointwise 'substShiftSExpr'.
substShiftSExprs :: foreach (c :: Nat) (s :: SExpr) (es :: List SExpr) -> substSExprs c s (shiftSExprs c es) :~: es
substShiftSExprs _ _ [] = Refl
substShiftSExprs c s (e : es) = case substShiftSExpr c s e of
    Refl -> case substShiftSExprs c s es of Refl -> Refl

-- | Shifting commutes with substitution on 'SExpr' when @c1 <= c2@.
shiftSubstSExpr ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (s :: SExpr) (e :: SExpr) ->
    shiftSExpr c1 (substSExpr c2 s e) :~: substSExpr (Succ c2) (shiftSExpr c1 s) (shiftSExpr c1 e)
shiftSubstSExpr c1 c2 le s (SEVar x) = case tri x c2 of
    TriLt ltXC2 -> case thickLt c2 x ltXC2 of
        Refl -> case dich c1 x of
            DichGt ltXC1 -> case shiftVarLt c1 x ltXC1 of
                Refl -> case thickLt (Succ c2) x (leSuccR ltXC2) of Refl -> Refl
            DichLe leC1X -> case shiftVarGe c1 x leC1X of
                Refl -> case thickLt (Succ c2) (Succ x) (LESucc ltXC2) of Refl -> Refl
    TriEq Refl -> case thickEq c2 of
        Refl -> case shiftVarGe c1 c2 le of
            Refl -> case thickEq (Succ c2) of Refl -> Refl
    TriGt k Refl leC2K -> case thickGt c2 k leC2K of
        Refl -> case shiftVarGe c1 k (leTrans le leC2K) of
            Refl -> case shiftVarGe c1 (Succ k) (leTrans le (leSuccR leC2K)) of
                Refl -> case thickGt (Succ c2) (Succ k) (LESucc leC2K) of Refl -> Refl
shiftSubstSExpr _ _ _ _ SEUnit = Refl
shiftSubstSExpr _ _ _ _ (SEBool _) = Refl
shiftSubstSExpr c1 c2 le s (SEIf e t f) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExpr c1 c2 le s t of
        Refl -> case shiftSubstSExpr c1 c2 le s f of Refl -> Refl
shiftSubstSExpr _ _ _ _ SEZero = Refl
shiftSubstSExpr c1 c2 le s (SESucc e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SENatCase e z sc) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExpr c1 c2 le s z of
        Refl -> case shiftSubstSExpr c1 c2 le s sc of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEPair a b) = case shiftSubstSExpr c1 c2 le s a of
    Refl -> case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEFst p) = case shiftSubstSExpr c1 c2 le s p of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SESnd p) = case shiftSubstSExpr c1 c2 le s p of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELam b) =
    case shiftSubstSExpr (Succ c1) (Succ c2) (LESucc le) (shiftSExpr Zero s) b of
        Refl -> case shiftShiftSExpr Zero c1 LEZero s of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEApp f e) = case shiftSubstSExpr c1 c2 le s f of
    Refl -> case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELet e b) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExpr (Succ c1) (Succ c2) (LESucc le) (shiftSExpr Zero s) b of
        Refl -> case shiftShiftSExpr Zero c1 LEZero s of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SESLam b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SESApp e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELtLam b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELtApp e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELeLam b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELeApp e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEDelay b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEForce e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr _ _ _ _ SENil = Refl
shiftSubstSExpr c1 c2 le s (SECons x xs) = case shiftSubstSExpr c1 c2 le s x of
    Refl -> case shiftSubstSExpr c1 c2 le s xs of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEListCase e n cs) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExpr c1 c2 le s n of
        Refl -> case shiftSubstSExpr c1 c2 le s cs of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SECon _ _ _ es) = case shiftSubstSExprs c1 c2 le s es of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SECase e alts) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExprs c1 c2 le s alts of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SECoerceSize e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SECloseCo e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr _ _ _ _ SEAbsurdSize = Refl
shiftSubstSExpr c1 c2 le s (SEFixSize b) =
    case shiftSubstSExpr (Succ c1) (Succ c2) (LESucc le) (shiftSExpr Zero s) b of
        Refl -> case shiftShiftSExpr Zero c1 LEZero s of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SETLam b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SETApp e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl

-- | Pointwise 'shiftSubstSExpr'.
shiftSubstSExprs ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (s :: SExpr) (es :: List SExpr) ->
    shiftSExprs c1 (substSExprs c2 s es) :~: substSExprs (Succ c2) (shiftSExpr c1 s) (shiftSExprs c1 es)
shiftSubstSExprs _ _ _ _ [] = Refl
shiftSubstSExprs c1 c2 le s (e : es) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExprs c1 c2 le s es of Refl -> Refl

-- | Variable case for composing 'substSExpr' with 'parSubstSExpr'.
substEvalSSub ::
    foreach (c :: Nat) (u :: SExpr) (s :: SSub) (x :: Nat) ->
    substSExpr c (shiftSExprN c u) (evalSSub (liftSSubN c (SSubLift s)) x)
        :~: evalSSub (liftSSubN c (SSubCons u s)) x
substEvalSSub Zero _ _ Zero = Refl
substEvalSSub Zero u s (Succ x) = substShiftSExpr Zero u (evalSSub s x)
substEvalSSub (Succ _) _ _ Zero = Refl
substEvalSSub (Succ c) u s (Succ x) =
    case shiftSubstSExpr Zero c LEZero (shiftSExprN c u) (evalSSub (liftSSubN c (SSubLift s)) x) of
        Refl -> case substEvalSSub c u s x of Refl -> Refl

-- | Beta-substitution law for parallel substitution (unconditional for any term @u@).
substParSubst ::
    foreach (c :: Nat) (u :: SExpr) (s :: SSub) (e :: SExpr) ->
    substSExpr c (shiftSExprN c u) (parSubstSExpr (liftSSubN c (SSubLift s)) e)
        :~: parSubstSExpr (liftSSubN c (SSubCons u s)) e
substParSubst c u s (SEVar x) = substEvalSSub c u s x
substParSubst _ _ _ SEUnit = Refl
substParSubst _ _ _ (SEBool _) = Refl
substParSubst c u s (SEIf e t f) = case substParSubst c u s e of
    Refl -> case substParSubst c u s t of
        Refl -> case substParSubst c u s f of Refl -> Refl
substParSubst _ _ _ SEZero = Refl
substParSubst c u s (SESucc e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SENatCase e z sc) = case substParSubst c u s e of
    Refl -> case substParSubst c u s z of
        Refl -> case substParSubst c u s sc of Refl -> Refl
substParSubst c u s (SEPair a b) = case substParSubst c u s a of
    Refl -> case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SEFst p) = case substParSubst c u s p of Refl -> Refl
substParSubst c u s (SESnd p) = case substParSubst c u s p of Refl -> Refl
substParSubst c u s (SELam b) = case substParSubst (Succ c) u s b of Refl -> Refl
substParSubst c u s (SEApp f e) = case substParSubst c u s f of
    Refl -> case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SELet e b) = case substParSubst c u s e of
    Refl -> case substParSubst (Succ c) u s b of Refl -> Refl
substParSubst c u s (SESLam b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SESApp e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SELtLam b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SELtApp e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SELeLam b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SELeApp e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SEDelay b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SEForce e) = case substParSubst c u s e of Refl -> Refl
substParSubst _ _ _ SENil = Refl
substParSubst c u s (SECons x xs) = case substParSubst c u s x of
    Refl -> case substParSubst c u s xs of Refl -> Refl
substParSubst c u s (SEListCase e n cs) = case substParSubst c u s e of
    Refl -> case substParSubst c u s n of
        Refl -> case substParSubst c u s cs of Refl -> Refl
substParSubst c u s (SECon _ _ _ es) = case substParSubsts c u s es of Refl -> Refl
substParSubst c u s (SECase e alts) = case substParSubst c u s e of
    Refl -> case substParSubsts c u s alts of Refl -> Refl
substParSubst c u s (SECoerceSize e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SECloseCo e) = case substParSubst c u s e of Refl -> Refl
substParSubst _ _ _ SEAbsurdSize = Refl
substParSubst c u s (SEFixSize b) = case substParSubst (Succ c) u s b of Refl -> Refl
substParSubst c u s (SETLam b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SETApp e) = case substParSubst c u s e of Refl -> Refl

-- | Pointwise 'substParSubst'.
substParSubsts ::
    foreach (c :: Nat) (u :: SExpr) (s :: SSub) (es :: List SExpr) ->
    substSExprs c (shiftSExprN c u) (parSubstSExprs (liftSSubN c (SSubLift s)) es)
        :~: parSubstSExprs (liftSSubN c (SSubCons u s)) es
substParSubsts _ _ _ [] = Refl
substParSubsts c u s (e : es) = case substParSubst c u s e of
    Refl -> case substParSubsts c u s es of Refl -> Refl

-- | Parallel substitution preserves 'Lookup' into case alternatives.
lookupParSubstSExprs ::
    foreach (s :: SSub) ->
    Lookup alts c alt ->
    Lookup (parSubstSExprs s alts) c (parSubstSExpr s alt)
lookupParSubstSExprs _ LHere = LHere
lookupParSubstSExprs s (LThere l) = LThere (lookupParSubstSExprs s l)

-- | Semantic term environment mapping every variable in @g@ to a 'Red1' witness under 'SSub'.
type SEnv :: SSig -> Nat -> List STy -> SizeEnv -> STyCtx -> SSub -> Type
data SEnv sig tvCount ts rho g sub where
    SEnvNil :: SEnv sig tvCount ts rho [] SSubId
    SEnvCons ::
        forall sig tvCount ts rho g sub a.
        foreach (v :: SExpr) ->
        WfSTy sig tvCount SL1 a ->
        Red1 sig rho (instSTyTypes Zero ts a) v ->
        SEnv sig tvCount ts rho g sub ->
        SEnv sig tvCount ts rho (a : g) (SSubCons v sub)

-- | Extract 'WfCtx' from 'SEnv'.
senvWfCtx :: SEnv sig tvCount ts rho g sub -> WfCtx sig tvCount g
senvWfCtx SEnvNil = WfCtxNil
senvWfCtx (SEnvCons _ wf _ rest) = WfCtxCons wf (senvWfCtx rest)

-- | Look up a variable witness in 'SEnv'.
lookupSEnv :: Lookup g x a -> SEnv sig tvCount ts rho g sub -> Red1 sig rho (instSTyTypes Zero ts a) (evalSSub sub x)
lookupSEnv LHere (SEnvCons _ _ r _) = r
lookupSEnv (LThere l) (SEnvCons _ _ _ rest) = lookupSEnv l rest

-- | Shift 'SEnv' across a fresh size binder @m : rho@.
shiftSEnv ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (tvCount :: Nat) (ts :: List STy) (m :: Nat) (rho :: SizeEnv) (g :: STyCtx) (sub :: SSub) ->
    TSubEnv sig tvCount ts ->
    SEnv sig tvCount ts rho g sub ->
    SEnv sig tvCount (shiftSTysSize Zero ts) (m : rho) (shiftSTysSize Zero g) sub
shiftSEnv _ _ _ _ _ _ [] SSubId _ SEnvNil = SEnvNil
shiftSEnv sig ws tvCount ts m rho (a : g) (SSubCons v sub) tenv (SEnvCons _ wfa r1 rest) =
    let wfaClosed = wfInstSTyTypes Zero ts a tenv wfa
        r1' =
            case shiftSizeInstSTyTypes Zero Zero ts a of
                Refl -> red1ShiftFwd sig ws (instSTyTypes Zero ts a) wfaClosed Zero m rho r1
     in SEnvCons v (wfShiftSTySize Zero wfa) r1' (shiftSEnv sig ws tvCount ts m rho g sub tenv rest)

-- | Shift 'SEnv' across a fresh payload type binder @u : ts@.
shiftTypeSEnv ::
    foreach (tvCount :: Nat) (u :: STy) (ts :: List STy) (rho :: SizeEnv) (g :: STyCtx) (sub :: SSub) ->
    SEnv sig tvCount ts rho g sub ->
    SEnv sig (Succ tvCount) (u : ts) rho (shiftSTysType Zero g) sub
shiftTypeSEnv _ _ _ _ [] SSubId SEnvNil = SEnvNil
shiftTypeSEnv tvCount u ts rho (a : g) (SSubCons v sub) (SEnvCons _ wfa r1 rest) =
    let r1' = case instSTyTypesShiftType Zero u ts a of Refl -> r1
     in SEnvCons v (wfShiftSTyType Zero tvCount a wfa) r1' (shiftTypeSEnv tvCount u ts rho g sub rest)

--------------------------------------------------------------------------------
-- Fundamental theorem of the AVW17 logical relation
--------------------------------------------------------------------------------

-- | Bundled environment context for 'fundamentalCore' (keeps SCT call-graph arity small).
type FundCtx :: SSig -> SizeCtx -> Nat -> List STy -> STyCtx -> SizeEnv -> SSub -> Type
data FundCtx sig sctx tvCount ts g rho sub where
    MkFundCtx ::
        foreach (sctx :: SizeCtx) (tvCount :: Nat) (ts :: List STy) (g :: STyCtx) (rho :: SizeEnv) (sub :: SSub) ->
        TSubEnv sig tvCount ts ->
        SizeEnvOk sctx rho ->
        SEnv sig tvCount ts rho g sub ->
        FundCtx sig sctx tvCount ts g rho sub

-- | Pointwise 'Red0' witnesses for a list of constructor field expressions.
type Red0List :: SSig -> List STy -> SizeEnv -> List SExpr -> List STy -> SSub -> Type
data Red0List sig ts rho es fs sub where
    R0LNil :: Red0List sig ts rho [] [] sub
    R0LCons ::
        Red0 sig (instSTyTypes Zero ts f) rho (parSubstSExpr sub e) ->
        Red0List sig ts rho es fs sub ->
        Red0List sig ts rho (e : es) (f : fs) sub

-- | Pointwise 'RedAt' witnesses for each constructor alternative in 'SAltsOk'.
type SAltsRed :: SSig -> List STy -> SLevel -> List STy -> ExtSizeExpr -> List SConSpec -> List SExpr -> STy -> SizeEnv -> SSub -> Type
data SAltsRed sig ts lvl args s cons alts r rho sub where
    SAltsRedNil :: SAltsRed sig ts lvl args s [] [] r rho sub
    SAltsRedCons ::
        RedAt sig lvl rho (instSTyTypes Zero ts (conAltTy args s con r)) (parSubstSExpr sub alt) ->
        SAltsRed sig ts lvl args s cons alts r rho sub ->
        SAltsRed sig ts lvl args s (con : cons) (alt : alts) r rho sub

-- | Result of looking up constructor @c@ inside 'SAltsRed'.
data AltRedLookup (sig :: SSig) (ts :: List STy) (lvl :: SLevel) (args :: List STy) (s :: ExtSizeExpr) (con :: SConSpec) (alts :: List SExpr) (c :: Nat) (r :: STy) (rho :: SizeEnv) (sub :: SSub) where
    MkAltRedLookup ::
        forall sig ts lvl args s con alts c r rho sub.
        foreach (alt :: SExpr) ->
        Lookup alts c alt ->
        RedAt sig lvl rho (instSTyTypes Zero ts (conAltTy args s con r)) (parSubstSExpr sub alt) ->
        AltRedLookup sig ts lvl args s con alts c r rho sub

-- | Extract the matching alternative expression and 'RedAt' witness from 'SAltsRed'.
lookupSAltsRed ::
    foreach (alts :: List SExpr) ->
    Lookup cons c con ->
    SAltsRed sig ts lvl args s cons alts r rho sub ->
    AltRedLookup sig ts lvl args s con alts c r rho sub
lookupSAltsRed (alt : _) LHere (SAltsRedCons rAlt _) = MkAltRedLookup alt LHere rAlt
lookupSAltsRed (_ : alts) (LThere l) (SAltsRedCons _ rest) = case lookupSAltsRed alts l rest of
    MkAltRedLookup alt la rAlt -> MkAltRedLookup alt (LThere la) rAlt

-- | Fundamental theorem: every well-typed sized expression is reducible at its instantiated type.
fundamental ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (sctx :: SizeCtx) (tvCount :: Nat) (ts :: List STy) (g :: STyCtx) (lvl :: SLevel) (e :: SExpr) (a :: STy) (rho :: SizeEnv) (sub :: SSub) ->
    TSubEnv sig tvCount ts ->
    SizeEnvOk sctx rho ->
    SEnv sig tvCount ts rho g sub ->
    SHasType sig sctx tvCount g lvl e a ->
    RedAt sig lvl rho (instSTyTypes Zero ts a) (parSubstSExpr sub e)
fundamental sig ws sctx tvCount ts g lvl e a rho sub tenv ok env deriv =
    fundamentalCore sig ws (MkFundCtx sctx tvCount ts g rho sub tenv ok env) lvl e a deriv

-- | Evaluate a list of constructor field typing derivations with 'fundamentalCore'.
fundamentalList ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    FundCtx sig sctx tvCount ts g rho sub ->
    foreach (es :: List SExpr) (fs :: List STy) ->
    SHasTypes sig sctx tvCount g es fs ->
    Red0List sig ts rho es fs sub
fundamentalList _ _ _ [] [] STysNil = R0LNil
fundamentalList sig ws fctx (e : es) (f : fs) (STysCons de des) =
    R0LCons
        (fundamentalCore sig ws fctx SL0 e f de)
        (fundamentalList sig ws fctx es fs des)

-- | Evaluate all case-alternative typing derivations with 'fundamentalCore'.
fundamentalAlts ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    FundCtx sig sctx tvCount ts g rho sub ->
    foreach (lvl :: SLevel) (args :: List STy) (s :: ExtSizeExpr) (cons :: List SConSpec) (alts :: List SExpr) (r :: STy) ->
    SAltsOk sig sctx tvCount g lvl args s cons alts r ->
    SAltsRed sig ts lvl args s cons alts r rho sub
fundamentalAlts _ _ _ _ _ _ [] [] _ SAltsNil = SAltsRedNil
fundamentalAlts sig ws fctx lvl args s (con : cons) (alt : alts) r (SAltsCons dAlt rest) =
    SAltsRedCons
        (fundamentalCore sig ws fctx lvl alt (conAltTy args s con r) dAlt)
        (fundamentalAlts sig ws fctx lvl args s cons alts r rest)

-- | Core structural recursion of the fundamental theorem (bundled 'FundCtx').
fundamentalCore ::
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    FundCtx sig sctx tvCount ts g rho sub ->
    foreach (lvl :: SLevel) (e :: SExpr) (a :: STy) ->
    SHasType sig sctx tvCount g lvl e a ->
    RedAt sig lvl rho (instSTyTypes Zero ts a) (parSubstSExpr sub e)
fundamentalCore sig ws fctx@(MkFundCtx sctx tvCount ts g rho sub tenv ok env) lvl e a deriv = case deriv of
    STyVar l wf ->
        red1ToRedAt lvl (wfInstSTyTypes Zero ts a tenv wf) (lookupSEnv l env)
    STySubLevel d ->
        let wf0 = shasTypeWf tvCount g SL0 a (senvWfCtx env) d
         in R1Base (wfInstSTyTypes Zero ts a tenv wf0) (fundamentalCore sig ws fctx SL0 e a d)
    STyUnit -> MkRedUnit StarRefl
    STyBool -> case e of
        SEBool b -> MkRedBool b StarRefl
    STyIf dScrut dT dF -> case e of
        SEIf scrut eT eF ->
            elimRedBool
                (fundamentalCore sig ws fctx SL0 scrut STBool dScrut)
                ( \st ->
                    redAtExpand
                        @sig
                        @rho
                        @(SEIf (parSubstSExpr sub scrut) (parSubstSExpr sub eT) (parSubstSExpr sub eF))
                        @(parSubstSExpr sub eT)
                        lvl
                        (instSTyTypes Zero ts a)
                        (sStepsTrans (sStepsIfScrut st) (sStepsSingle SSIfTrue))
                        (fundamentalCore sig ws fctx lvl eT a dT)
                )
                ( \st ->
                    redAtExpand
                        @sig
                        @rho
                        @(SEIf (parSubstSExpr sub scrut) (parSubstSExpr sub eT) (parSubstSExpr sub eF))
                        @(parSubstSExpr sub eF)
                        lvl
                        (instSTyTypes Zero ts a)
                        (sStepsTrans (sStepsIfScrut st) (sStepsSingle SSIfFalse))
                        (fundamentalCore sig ws fctx lvl eF a dF)
                )
    STyZero -> MkRedNatZ StarRefl
    STySucc de -> case e of
        SESucc e0 -> MkRedNatS (parSubstSExpr sub e0) StarRefl (fundamentalCore sig ws fctx SL0 e0 STNat de)
    STyNatCase dScrut dZ dS -> case e of
        SENatCase scrut eZ eS ->
            elimRedNat
                (fundamentalCore sig ws fctx SL0 scrut STNat dScrut)
                ( \st ->
                    redAtExpand
                        @sig
                        @rho
                        @(SENatCase (parSubstSExpr sub scrut) (parSubstSExpr sub eZ) (parSubstSExpr sub eS))
                        @(parSubstSExpr sub eZ)
                        lvl
                        (instSTyTypes Zero ts a)
                        (sStepsTrans (sStepsNatCaseScrut st) (sStepsSingle SSNatCaseZero))
                        (fundamentalCore sig ws fctx lvl eZ a dZ)
                )
                ( \n st rn ->
                    redAtExpand
                        @sig
                        @rho
                        @(SENatCase (parSubstSExpr sub scrut) (parSubstSExpr sub eZ) (parSubstSExpr sub eS))
                        @(SEApp (parSubstSExpr sub eS) n)
                        lvl
                        (instSTyTypes Zero ts a)
                        (sStepsTrans (sStepsNatCaseScrut st) (sStepsSingle SSNatCaseSucc))
                        (redAtApp @sig @rho @STNat @(instSTyTypes Zero ts a) @(parSubstSExpr sub eS) lvl n (fundamentalCore sig ws fctx lvl eS (STArr STNat a) dS) rn)
                )
    STyPair da db -> case e of
        SEPair ea eb -> case a of
            STProd ta tb ->
                MkRedProd
                    (parSubstSExpr sub ea)
                    (parSubstSExpr sub eb)
                    StarRefl
                    (fundamentalCore sig ws fctx SL0 ea ta da)
                    (fundamentalCore sig ws fctx SL0 eb tb db)
    STyFst tb dp -> case e of
        SEFst p ->
            elimRedProd
                (fundamentalCore sig ws fctx SL0 p (STProd a tb) dp)
                (\_ _ st ra _ -> red0Expand @sig (instSTyTypes Zero ts a) (sStepsTrans (sStepsFstScrut st) (sStepsSingle SSFstBeta)) ra)
    STySnd ta dp -> case e of
        SESnd p ->
            elimRedProd
                (fundamentalCore sig ws fctx SL0 p (STProd ta a) dp)
                (\_ _ st _ rb -> red0Expand @sig (instSTyTypes Zero ts a) (sStepsTrans (sStepsSndScrut st) (sStepsSingle SSSndBeta)) rb)
    STyLam wfa db -> case e of
        SELam body -> case a of
            STArr ta tb ->
                let wfaClosed = wfInstSTyTypes Zero ts ta tenv wfa
                 in mkRedAtArr
                        @sig
                        @rho
                        @(instSTyTypes Zero ts ta)
                        @(instSTyTypes Zero ts tb)
                        @(SELam (parSubstSExpr (SSubLift sub) body))
                        lvl
                        wfaClosed
                        (MkSNormalizes (SELam (parSubstSExpr (SSubLift sub) body)) StarRefl SVLam)
                        ( \x rx ->
                            case substParSubst Zero x sub body of
                                Refl ->
                                    redAtExpand
                                        @sig
                                        @rho
                                        @(SEApp (SELam (parSubstSExpr (SSubLift sub) body)) x)
                                        @(parSubstSExpr (SSubCons x sub) body)
                                        lvl
                                        (instSTyTypes Zero ts tb)
                                        (sStepsSingle SSAppBeta)
                                        (fundamentalCore sig ws (MkFundCtx sctx tvCount ts (ta : g) rho (SSubCons x sub) tenv ok (SEnvCons x (WfST0To1 wfa) (R1Base wfaClosed rx) env)) lvl body tb db)
                        )
    STyApp ta df dx -> case e of
        SEApp f x ->
            redAtApp
                @sig
                @rho
                @(instSTyTypes Zero ts ta)
                @(instSTyTypes Zero ts a)
                @(parSubstSExpr sub f)
                lvl
                (parSubstSExpr sub x)
                (fundamentalCore sig ws fctx lvl f (STArr ta a) df)
                (fundamentalCore sig ws fctx SL0 x ta dx)
    STyLet lvl1 ta de db -> case e of
        SELet e0 b0 ->
            let wfA = shasTypeWf tvCount g lvl1 ta (senvWfCtx env) de
                rE = fundamentalCore sig ws fctx lvl1 e0 ta de
                rE1 = redAtToRed1 @sig @rho @(instSTyTypes Zero ts ta) @(parSubstSExpr sub e0) lvl1 (wfInstSTyTypes Zero ts ta tenv wfA) rE
             in case substParSubst Zero (parSubstSExpr sub e0) sub b0 of
                    Refl ->
                        redAtExpand
                            @sig
                            @rho
                            @(SELet (parSubstSExpr sub e0) (parSubstSExpr (SSubLift sub) b0))
                            @(parSubstSExpr (SSubCons (parSubstSExpr sub e0) sub) b0)
                            lvl
                            (instSTyTypes Zero ts a)
                            (sStepsSingle SSLetBeta)
                            (fundamentalCore sig ws (MkFundCtx sctx tvCount ts (ta : g) rho (SSubCons (parSubstSExpr sub e0) sub) tenv ok (SEnvCons (parSubstSExpr sub e0) (wfLiftTo1 lvl1 wfA) rE1 env)) lvl b0 a db)
    STySLam db -> case e of
        SESLam body -> case a of
            STAllSize b ->
                mkRedAtAllSize
                    @sig
                    @rho
                    @(instSTyTypes Zero (shiftSTysSize Zero ts) b)
                    @(SESLam (parSubstSExpr sub body))
                    lvl
                    (MkSNormalizes (SESLam (parSubstSExpr sub body)) StarRefl SVSLam)
                    ( \m ->
                        redAtExpand
                            @sig
                            @(m : rho)
                            @(SESApp (SESLam (parSubstSExpr sub body)))
                            @(parSubstSExpr sub body)
                            lvl
                            (instSTyTypes Zero (shiftSTysSize Zero ts) b)
                            (sStepsSingle SSSLamBeta)
                            ( fundamentalCore
                                sig
                                ws
                                ( MkFundCtx
                                    (shiftSizeCtx Zero sctx)
                                    tvCount
                                    (shiftSTysSize Zero ts)
                                    (shiftSTysSize Zero g)
                                    (m : rho)
                                    sub
                                    (shiftTSubEnv Zero tenv)
                                    (sizeEnvOkShift m rho sctx ok)
                                    (shiftSEnv sig ws tvCount ts m rho g sub tenv env)
                                )
                                lvl
                                body
                                b
                                db
                            )
                    )
    STySApp b r df -> case e of
        SESApp f ->
            let wfb = wfExtractAllSize (shasTypeWf tvCount g lvl (STAllSize b) (senvWfCtx env) df)
                rF = redAtSApp @sig @rho @(instSTyTypes Zero (shiftSTysSize Zero ts) b) @(parSubstSExpr sub f) lvl (evalSize rho r) (fundamentalCore sig ws fctx lvl f (STAllSize b) df)
             in case substSizeInstSTyTypes Zero r Zero (shiftSTysSize Zero ts) b of
                    Refl -> case substShiftSTysSize Zero r ts of
                        Refl ->
                            redAtSubstFwd
                                @(SESApp (parSubstSExpr sub f))
                                sig
                                ws
                                lvl
                                (instSTyTypes Zero (shiftSTysSize Zero ts) b)
                                (wfInstSTyTypes Zero (shiftSTysSize Zero ts) b (shiftTSubEnv Zero tenv) wfb)
                                Zero
                                r
                                rho
                                rF
    STyLtLam db -> case e of
        SELtLam body -> case a of
            STLtArr i s b ->
                mkRedAtLtArr
                    @sig
                    @rho
                    @i
                    @s
                    @(instSTyTypes Zero ts b)
                    @(SELtLam (parSubstSExpr sub body))
                    lvl
                    (MkSNormalizes (SELtLam (parSubstSExpr sub body)) StarRefl SVLtLam)
                    ( \lt ->
                        redAtExpand
                            @sig
                            @rho
                            @(SELtApp (SELtLam (parSubstSExpr sub body)))
                            @(parSubstSExpr sub body)
                            lvl
                            (instSTyTypes Zero ts b)
                            (sStepsSingle SSLtBeta)
                            (fundamentalCore sig ws (MkFundCtx (CstLt i s : sctx) tvCount ts g rho sub tenv (SEOConsLt lt ok) env) lvl body b db)
                    )
    STyLtApp i s ltP df -> case e of
        SELtApp f ->
            redAtLtApp
                @sig
                @rho
                @i
                @s
                @(instSTyTypes Zero ts a)
                @(parSubstSExpr sub f)
                lvl
                (fundamentalCore sig ws fctx lvl f (STLtArr i s a) df)
                (sizeLtSound rho i s ok ltP)
    STyLeLam db -> case e of
        SELeLam body -> case a of
            STLeArr s1 s2 b ->
                mkRedAtLeArr
                    @sig
                    @rho
                    @s1
                    @s2
                    @(instSTyTypes Zero ts b)
                    @(SELeLam (parSubstSExpr sub body))
                    lvl
                    (MkSNormalizes (SELeLam (parSubstSExpr sub body)) StarRefl SVLeLam)
                    ( \le ->
                        redAtExpand
                            @sig
                            @rho
                            @(SELeApp (SELeLam (parSubstSExpr sub body)))
                            @(parSubstSExpr sub body)
                            lvl
                            (instSTyTypes Zero ts b)
                            (sStepsSingle SSLeBeta)
                            (fundamentalCore sig ws (MkFundCtx (CstLe s1 s2 : sctx) tvCount ts g rho sub tenv (SEOConsLe le ok) env) lvl body b db)
                    )
    STyLeApp s1 s2 leP df -> case e of
        SELeApp f ->
            redAtLeApp
                @sig
                @rho
                @s1
                @s2
                @(instSTyTypes Zero ts a)
                @(parSubstSExpr sub f)
                lvl
                (fundamentalCore sig ws fctx lvl f (STLeArr s1 s2 a) df)
                (sizeLeSound rho s1 s2 ok leP)
    STyDelay db -> case e of
        SEDelay body -> case a of
            STDelayed s b ->
                MkRedDelay
                    (MkSNormalizes (SEDelay (parSubstSExpr sub body)) StarRefl SVDelay)
                    ( \m lt ->
                        let ok' = SEOConsLt (case evalExtSizeShift Zero m rho s of Refl -> lt) (sizeEnvOkShift m rho sctx ok)
                         in red0Expand
                                @sig
                                (instSTyTypes Zero (shiftSTysSize Zero ts) b)
                                (sStepsSingle SSForceBeta)
                                ( fundamentalCore
                                    sig
                                    ws
                                    ( MkFundCtx
                                        (CstLt (SVar Zero) (shiftExtSize Zero s) : shiftSizeCtx Zero sctx)
                                        tvCount
                                        (shiftSTysSize Zero ts)
                                        (shiftSTysSize Zero g)
                                        (m : rho)
                                        sub
                                        (shiftTSubEnv Zero tenv)
                                        ok'
                                        (shiftSEnv sig ws tvCount ts m rho g sub tenv env)
                                    )
                                    SL0
                                    body
                                    b
                                    db
                                )
                    )
    STyForce s b j ltP de -> case e of
        SEForce e0 ->
            let wfb = wfExtractDelayed (shasTypeWf tvCount g SL0 (STDelayed s b) (senvWfCtx env) de)
             in case fundamentalCore sig ws fctx SL0 e0 (STDelayed s b) de of
                    MkRedDelay _ fn ->
                        case substSizeInstSTyTypes Zero j Zero (shiftSTysSize Zero ts) b of
                            Refl -> case substShiftSTysSize Zero j ts of
                                Refl ->
                                    red0SubstFwd
                                        sig
                                        ws
                                        (instSTyTypes Zero (shiftSTysSize Zero ts) b)
                                        (wfInstSTyTypes Zero (shiftSTysSize Zero ts) b (shiftTSubEnv Zero tenv) wfb)
                                        Zero
                                        j
                                        rho
                                        (fn (evalSize rho j) (sizeLtSound rho j s ok ltP))
    STyNil _ -> case a of
        STList s _ -> case evalExtSize rho s of
            FinNat _ -> MkSListVal (SLVFin (SLVNil StarRefl))
            Infty -> MkSListVal (SLVInfty Zero (SLVNil StarRefl))
    STyCons j ltP dx dxs -> case e of
        SECons x xs -> case a of
            STList s ta ->
                let rx = fundamentalCore sig ws fctx SL0 x ta dx
                    rxs = fundamentalCore sig ws fctx SL0 xs (STList (EFin j) ta) dxs
                 in case rxs of
                        MkSListVal (SLVFin slf) -> case sizeLtSound rho j s ok ltP of
                            NatInfLTFin lt -> MkSListVal (SLVFin (SLVCons (evalSize rho j) (parSubstSExpr sub x) (parSubstSExpr sub xs) lt StarRefl rx slf))
                            NatInfLTInfty -> MkSListVal (SLVInfty (Succ (evalSize rho j)) (SLVCons (evalSize rho j) (parSubstSExpr sub x) (parSubstSExpr sub xs) (leRefl (Succ (evalSize rho j))) StarRefl rx slf))
    STyListCase s ta dScrut dNil dCons -> case e of
        SEListCase scrut eNil eCons ->
            let wfa = wfExtractList (shasTypeWf tvCount g SL0 (STList s ta) (senvWfCtx env) dScrut)
                wfa' = wfInstSTyTypes Zero ts ta tenv wfa
                wfr = shasTypeWf tvCount g lvl a (senvWfCtx env) dNil
                wfr' = wfInstSTyTypes Zero ts a tenv wfr
                consTy =
                    STAllSize
                        ( STLtArr
                            (SVar Zero)
                            (shiftExtSize Zero s)
                            (STArr (shiftSTySize Zero ta) (STArr (STList (EFin (SVar Zero)) (shiftSTySize Zero ta)) (shiftSTySize Zero a)))
                        )
                rNil = fundamentalCore sig ws fctx lvl eNil a dNil
                rCons = fundamentalCore sig ws fctx lvl eCons consTy dCons
                goListCase ::
                    forall (n0 :: Nat).
                    WfSTy sig Zero SL0 (instSTyTypes Zero ts ta) ->
                    WfSTy sig Zero lvl (instSTyTypes Zero ts a) ->
                    (forall (m0 :: Nat). LTNat m0 n0 -> NatInfLT m0 (evalExtSize rho s)) ->
                    SListValFin (Red0 sig (instSTyTypes Zero ts ta)) n0 rho (parSubstSExpr sub scrut) ->
                    RedAt sig lvl rho (instSTyTypes Zero ts a) (SEListCase (parSubstSExpr sub scrut) (parSubstSExpr sub eNil) (parSubstSExpr sub eCons))
                goListCase _ _ _ (SLVNil st) =
                    redAtExpand
                        @sig
                        @rho
                        @(SEListCase (parSubstSExpr sub scrut) (parSubstSExpr sub eNil) (parSubstSExpr sub eCons))
                        @(parSubstSExpr sub eNil)
                        lvl
                        (instSTyTypes Zero ts a)
                        (sStepsTrans (sStepsListCaseScrut st) (sStepsSingle SSListCaseNil))
                        rNil
                goListCase wfa0 wfr0 mkLt (SLVCons m x xs lt st rx rxs) =
                    let ltExt = mkLt lt
                     in case shiftSizeInstSTyTypes Zero Zero ts ta of
                            Refl -> case shiftSizeInstSTyTypes Zero Zero ts a of
                                Refl -> case evalExtSizeShift Zero m rho s of
                                    Refl ->
                                        let rCons1 =
                                                redAtSApp
                                                    @sig
                                                    @rho
                                                    @(STLtArr (SVar Zero) (shiftExtSize Zero s) (STArr (shiftSTySize Zero (instSTyTypes Zero ts ta)) (STArr (STList (EFin (SVar Zero)) (shiftSTySize Zero (instSTyTypes Zero ts ta))) (shiftSTySize Zero (instSTyTypes Zero ts a)))))
                                                    @(parSubstSExpr sub eCons)
                                                    lvl
                                                    m
                                                    rCons
                                            rCons2 =
                                                redAtLtApp
                                                    @sig
                                                    @(m : rho)
                                                    @(SVar Zero)
                                                    @(shiftExtSize Zero s)
                                                    @(STArr (shiftSTySize Zero (instSTyTypes Zero ts ta)) (STArr (STList (EFin (SVar Zero)) (shiftSTySize Zero (instSTyTypes Zero ts ta))) (shiftSTySize Zero (instSTyTypes Zero ts a))))
                                                    @(SESApp (parSubstSExpr sub eCons))
                                                    lvl
                                                    rCons1
                                                    ltExt
                                            rx' = red0ShiftFwd sig ws (instSTyTypes Zero ts ta) wfa0 Zero m rho rx
                                            rxs' = MkSListVal (SLVFin (mapSListFin (leRefl m) (red0ShiftFwd sig ws (instSTyTypes Zero ts ta) wfa0 Zero m rho) rxs))
                                            rRes1 =
                                                redAtApp
                                                    @sig
                                                    @(m : rho)
                                                    @(shiftSTySize Zero (instSTyTypes Zero ts ta))
                                                    @(STArr (STList (EFin (SVar Zero)) (shiftSTySize Zero (instSTyTypes Zero ts ta))) (shiftSTySize Zero (instSTyTypes Zero ts a)))
                                                    @(SELtApp (SESApp (parSubstSExpr sub eCons)))
                                                    lvl
                                                    x
                                                    rCons2
                                                    rx'
                                            rRes =
                                                redAtApp
                                                    @sig
                                                    @(m : rho)
                                                    @(STList (EFin (SVar Zero)) (shiftSTySize Zero (instSTyTypes Zero ts ta)))
                                                    @(shiftSTySize Zero (instSTyTypes Zero ts a))
                                                    @(SEApp (SELtApp (SESApp (parSubstSExpr sub eCons))) x)
                                                    lvl
                                                    xs
                                                    rRes1
                                                    rxs'
                                            rUnshifted =
                                                redAtShiftBwd
                                                    @(SEApp (SEApp (SELtApp (SESApp (parSubstSExpr sub eCons))) x) xs)
                                                    sig
                                                    ws
                                                    lvl
                                                    (instSTyTypes Zero ts a)
                                                    wfr0
                                                    Zero
                                                    m
                                                    rho
                                                    rRes
                                         in redAtExpand
                                                @sig
                                                @rho
                                                @(SEListCase (parSubstSExpr sub scrut) (parSubstSExpr sub eNil) (parSubstSExpr sub eCons))
                                                @(SEApp (SEApp (SELtApp (SESApp (parSubstSExpr sub eCons))) x) xs)
                                                lvl
                                                (instSTyTypes Zero ts a)
                                                (sStepsTrans (sStepsListCaseScrut st) (sStepsSingle SSListCaseCons))
                                                rUnshifted
             in case fundamentalCore sig ws fctx SL0 scrut (STList s ta) dScrut of
                    MkSListVal (SLVFin slf) -> goListCase wfa' wfr' NatInfLTFin slf
                    MkSListVal (SLVInfty _ slf) -> goListCase wfa' wfr' (\_ -> NatInfLTInfty) slf
    STyConMu ld lc eqLen was j csg des -> case e of
        SECon d c _ es -> case a of
            STMu _ s args -> case lookupDeclConsEq ld of
                Refl -> case lookupConSpec (lookupDeclCons sig d) lc of
                    Is (MkSCon _ fs) -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case lenInstSTysTypes Zero ts args of
                            Refl ->
                                let args' = instSTysTypes Zero ts args
                                    was' = wfInstSTysTypes Zero ts args tenv was
                                 in case lookupConToPathMu @sig @d @args' @(Red0Bin sig (MuDeclTree sig d args')) @BPHere lc Refl of
                                        MkLookupConPathMu lp eqSub -> case lookupWfSCon lc wfCons of
                                            WfSMuCon mfs -> case csg of
                                                CSGNoEx ->
                                                    let rfields = fundamentalList sig ws fctx es (instConFields False args s Size0 fs) des
                                                     in case evalExtSize rho s of
                                                            FinNat _ ->
                                                                MkMuVal
                                                                    ( MuFin
                                                                        ( MkMuValFinNoEx
                                                                            c
                                                                            (muFieldsCodes d False fs)
                                                                            (parSubstSExprs sub es)
                                                                            lp
                                                                            StarRefl
                                                                            (foldMuNoEx ts args args' s es fs Refl eqLen mfs eqSub rfields)
                                                                        )
                                                                    )
                                                            Infty ->
                                                                MkMuVal
                                                                    ( MuInfty
                                                                        Zero
                                                                        ( MkMuValFinNoEx
                                                                            c
                                                                            (muFieldsCodes d False fs)
                                                                            (parSubstSExprs sub es)
                                                                            lp
                                                                            StarRefl
                                                                            (foldMuNoEx ts args args' s es fs Refl eqLen mfs eqSub rfields)
                                                                        )
                                                                    )
                                                CSGEx ltP ->
                                                    let rfields = fundamentalList sig ws fctx es (instConFields True args s j fs) des
                                                     in case evalExtSize rho s of
                                                            FinNat n -> case sizeLtSound rho j s ok ltP of
                                                                NatInfLTFin lt ->
                                                                    let fs' = foldMuEx sig ws ts rho d args args' s j es fs ld Refl eqLen eqLen was' (evalSize rho j) n Refl lt mfs eqSub rfields
                                                                     in MkMuVal (MuFin (MkMuValFinEx c (muFieldsCodes d True fs) (evalSize rho j) (parSubstSExprs sub es) lp lt StarRefl fs'))
                                                            Infty -> case sizeLtSound rho j s ok ltP of
                                                                NatInfLTInfty ->
                                                                    let m = evalSize rho j
                                                                        lt = leRefl (Succ m)
                                                                        fs' = foldMuEx sig ws ts rho d args args' s j es fs ld Refl eqLen eqLen was' m (Succ m) Refl lt mfs eqSub rfields
                                                                     in MkMuVal (MuInfty (Succ m) (MkMuValFinEx c (muFieldsCodes d True fs) m (parSubstSExprs sub es) lp lt StarRefl fs'))
    STyCaseMu d s args ld eqLen was wfr dScrut altsOk -> case e of
        SECase scrut alts -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysTypes Zero ts args of
                    Refl ->
                        let was' = wfInstSTysTypes Zero ts args tenv was
                            wfr' = wfInstSTyTypes Zero ts a tenv wfr
                            ralts = fundamentalAlts sig ws fctx lvl args s (lookupDeclCons sig d) alts a altsOk
                            rScrut = fundamentalCore sig ws fctx SL0 scrut (STMu d s args) dScrut
                         in case evalExtSize rho s of
                                FinNat n -> case rScrut of
                                    MkMuVal (MuFin mv) -> elimMu @scrut sig ws ts lvl d s args alts a n rho sub ld eqLen eqLen was' wfr' wfCons ralts NatInfLTFin mv
                                Infty -> case rScrut of
                                    MkMuVal (MuInfty n mv) -> elimMu @scrut sig ws ts lvl d s args alts a n rho sub ld eqLen eqLen was' wfr' wfCons ralts (\_ -> NatInfLTInfty) mv
    STyConNu ld lc eqLen was des -> case e of
        SECon d c False es -> case a of
            STNu _ s args -> case lookupDeclConsEq ld of
                Refl -> case lookupConSpec (lookupDeclCons sig d) lc of
                    Is (MkSCon False fs) -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case lenInstSTysTypes Zero ts args of
                            Refl ->
                                let args' = instSTysTypes Zero ts args
                                    was' = wfInstSTysTypes Zero ts args tenv was
                                    rfields = fundamentalList sig ws fctx es (instConFields False args s Size0 fs) des
                                 in case lookupConToPathNu @sig @args' @(Red0Bin sig (NuDeclTree sig d args')) @BPHere lc Refl of
                                        MkLookupConPathNu lp eqSub -> case lookupWfSCon lc wfCons of
                                            WfSNuCon nfs -> case s of
                                                EFin i ->
                                                    let fs' = foldNuFin sig ws ts rho d args args' i es fs ld Refl eqLen eqLen was' nfs eqSub rfields
                                                     in MkNuVal (NuFin (MkNuValFin c (nuFieldsCodes fs) (parSubstSExprs sub es) lp StarRefl fs'))
                                                EInfty ->
                                                    MkNuVal
                                                        ( NuInfty
                                                            ( \n ->
                                                                let fs' = foldNuInfty sig ws ts rho d args args' es fs ld Refl eqLen eqLen was' n nfs eqSub rfields
                                                                 in MkNuValFin c (nuFieldsCodes fs) (parSubstSExprs sub es) lp StarRefl fs'
                                                            )
                                                        )
    STyCaseNu d s args ld eqLen was _ dScrut altsOk -> case e of
        SECase scrut alts -> case lookupDeclConsEq ld of
            Refl -> case lookupWfSDecl ws ld of
                WfSDecl wfCons -> case lenInstSTysTypes Zero ts args of
                    Refl ->
                        let was' = wfInstSTysTypes Zero ts args tenv was
                            ralts = fundamentalAlts sig ws fctx lvl args s (lookupDeclCons sig d) alts a altsOk
                         in case fundamentalCore sig ws fctx SL0 scrut (STNu d s args) dScrut of
                                MkNuVal nvOrd -> elimNu @scrut sig ws ts lvl d s args alts a rho sub ld eqLen eqLen was' wfCons ralts nvOrd
    STyCoerceSize ta subP wfb de -> case e of
        SECoerceSize e0 ->
            let wfa = shasTypeWf tvCount g lvl ta (senvWfCtx env) de
             in redAtExpand
                    @sig
                    @rho
                    @(SECoerceSize (parSubstSExpr sub e0))
                    @(parSubstSExpr sub e0)
                    lvl
                    (instSTyTypes Zero ts a)
                    (sStepsSingle SSCoerceSize)
                    (sizeSubSoundAt @(parSubstSExpr sub e0) sig ws lvl sctx tvCount ts ta a tenv subP wfa wfb rho ok (fundamentalCore sig ws fctx lvl e0 ta de))
    STyCloseCo ld eqLen was de -> case e of
        SECloseCo e0 -> case a of
            STNu d EInfty args -> case lookupDeclConsEq ld of
                Refl -> case lookupWfSDecl ws ld of
                    WfSDecl wfCons -> case lenInstSTysTypes Zero ts args of
                        Refl ->
                            let args' = instSTysTypes Zero ts args
                                was' = wfInstSTysTypes Zero ts args tenv was
                             in case fundamentalCore sig ws fctx SL0 e0 (STAllSize (STNu d (EFin (SVar Zero)) (shiftSTysSize Zero args))) de of
                                    MkRedAllSize _ fn ->
                                        red0Expand
                                            @sig
                                            (STNu d EInfty args')
                                            (sStepsSingle SSCloseCo)
                                            ( MkNuVal
                                                ( NuInfty
                                                    ( \m ->
                                                        case shiftSizeInstSTysTypes Zero Zero ts args of
                                                            Refl -> case lenShiftSTysSizeRaw Zero args' of
                                                                Refl -> case fn m of
                                                                    MkNuVal (NuFin nv) ->
                                                                        let pr = red0ShiftBwdPayload sig ws args' was' Zero m rho
                                                                            rel = nuDeclEnvMapEq sig ws (lenSSig sig) d (ltToLe (lookupLtLen ld)) (shiftSTysSize Zero args') args' eqLen (m : rho) rho pr (lookupDeclCons sig d) wfCons
                                                                         in mapNuValFinEqBound m m (leRefl m) rel nv
                                                    )
                                                )
                                            )
    STyAbsurdSize j ltP _ -> noLtZero rho j ok ltP
    STyFixSize wfBody db -> case e of
        SEFixSize body -> case a of
            STAllSize bodyTy ->
                let fixE = SEFixSize (parSubstSExpr (SSubLift sub) body)
                    handle = SESLam (SELtLam (SESApp fixE))
                    ts1 = shiftSTysSize Zero ts
                    tenv1 = shiftTSubEnv Zero tenv
                    bodyTy' = instSTyTypes Zero ts1 bodyTy
                    wfBody' = wfInstSTyTypes Zero ts1 bodyTy tenv1 wfBody
                    normFix = MkSNormalizes (SESLam (substSExpr Zero handle (parSubstSExpr (SSubLift sub) body))) (sStepsSingle SSFixSize) SVSLam
                 in MkRedAllSize
                        normFix
                        ( fixIndRed0
                            @sig
                            @(instSTyTypes Zero (shiftSTysSize Zero ts) bodyTy)
                            @rho
                            @(SEFixSize (parSubstSExpr (SSubLift sub) body))
                            ( \m ih ->
                                let handleRed0 :: Red0 sig (fixHandleTy bodyTy') (m : rho) handle
                                    handleRed0 =
                                        MkRedAllSize
                                            (MkSNormalizes handle StarRefl SVSLam)
                                            ( \k ->
                                                MkRedLtArr
                                                    (MkSNormalizes (SELtLam (SESApp fixE)) (sStepsSingle SSSLamBeta) SVLtLam)
                                                    ( \(NatInfLTFin ltKM) ->
                                                        red0Expand
                                                            @sig
                                                            (shiftSTySize (Succ Zero) bodyTy')
                                                            (sStepsTrans (sStepsLtAppCong (sStepsSingle SSSLamBeta)) (sStepsSingle SSLtBeta))
                                                            (red0ShiftFwd sig ws bodyTy' wfBody' (Succ Zero) m (k : rho) (ih k ltKM))
                                                    )
                                            )
                                    handleRed1 :: Red1 sig (m : rho) (instSTyTypes Zero ts1 (fixHandleTy bodyTy)) handle
                                    handleRed1 =
                                        case shiftSizeInstSTyTypes (Succ Zero) Zero ts1 bodyTy of
                                            Refl -> case shiftShiftSTysSize @Zero @Zero LEZero ts of
                                                Refl -> R1Base (wfFixHandleTy wfBody') handleRed0
                                    env' = SEnvCons handle (WfST0To1 (wfFixHandleTy wfBody)) handleRed1 (shiftSEnv sig ws tvCount ts m rho g sub tenv env)
                                    steps2 = sStepsTrans (sStepsSAppCong (sStepsSingle SSFixSize)) (sStepsSingle SSSLamBeta)
                                 in case substParSubst Zero handle sub body of
                                        Refl ->
                                            red0Expand
                                                @sig
                                                bodyTy'
                                                steps2
                                                (fundamentalCore sig ws (MkFundCtx (shiftSizeCtx Zero sctx) tvCount ts1 (fixHandleTy bodyTy : shiftSTysSize Zero g) (m : rho) (SSubCons handle sub) tenv1 (sizeEnvOkShift m rho sctx ok) env') SL0 body bodyTy db)
                            )
                        )
    STyTLam db -> case e of
        SETLam body -> case a of
            STAllType b ->
                let wfb = shasTypeWf (Succ tvCount) (shiftSTysType Zero g) SL1 b (wfCtxShiftType Zero tvCount g (senvWfCtx env)) db
                 in R1AllType
                        (MkSNormalizes (SETLam (parSubstSExpr sub body)) StarRefl SVTLam)
                        ( \u wfu ->
                            case substInstSTyTypes Zero u ts b wfu tenv wfb of
                                Refl ->
                                    red1Expand
                                        @sig
                                        (instSTyTypes Zero (u : ts) b)
                                        (sStepsSingle SSTLamBeta)
                                        (fundamentalCore sig ws (MkFundCtx sctx (Succ tvCount) (u : ts) (shiftSTysType Zero g) rho sub (TSCons u wfu tenv) ok (shiftTypeSEnv tvCount u ts rho g sub env)) SL1 body b db)
                        )
    STyTApp b u wfu df -> case e of
        SETApp f ->
            let wfb = wfExtractAllType (shasTypeWf tvCount g SL1 (STAllType b) (senvWfCtx env) df)
                u' = instSTyTypes Zero ts u
                wfu' = wfInstSTyTypes Zero ts u tenv wfu
             in case fundamentalCore sig ws fctx SL1 f (STAllType b) df of
                    R1Base wfSub _ -> case wfSub of {}
                    R1AllType _ fn ->
                        case substInstSTyTypes Zero u' ts b wfu' tenv wfb of
                            Refl -> case substInstSTyTypesClosed Zero u ts b wfu of
                                Refl -> fn u' wfu'

-- | Recover the retained 'SConSpec' from a constructor 'Lookup' witness.
lookupConSpec :: foreach (cons :: List SConSpec) -> Lookup cons c spec -> Is spec
lookupConSpec (x : _) LHere = Is x
lookupConSpec (_ : xs) (LThere l) = lookupConSpec xs l

-- | Repeated zero-cutoff type-variable shift on 'STy'.
shiftSTyTypeN :: Nat -> STy -> STy
shiftSTyTypeN Zero u = u
shiftSTyTypeN (Succ k) u = shiftSTyType Zero (shiftSTyTypeN k u)

-- | Add @k@ to every type variable in a Level-0 'STy'.
addTyVars :: Nat -> STy -> STy
addTyVars k (STVar y) = STVar (plusN k y)
addTyVars _ STUnit = STUnit
addTyVars _ STBool = STBool
addTyVars _ STNat = STNat
addTyVars k (STProd a b) = STProd (addTyVars k a) (addTyVars k b)
addTyVars k (STArr a b) = STArr (addTyVars k a) (addTyVars k b)
addTyVars k (STAllSize b) = STAllSize (addTyVars k b)
addTyVars k (STLtArr i s b) = STLtArr i s (addTyVars k b)
addTyVars k (STLeArr s1 s2 b) = STLeArr s1 s2 (addTyVars k b)
addTyVars k (STDelayed s b) = STDelayed s (addTyVars k b)
addTyVars k (STList s a) = STList s (addTyVars k a)
addTyVars k (STMu d s as) = STMu d s (addTyVarsList k as)
addTyVars k (STNu d s as) = STNu d s (addTyVarsList k as)
addTyVars _ (STAllType b) = STAllType b

-- | Pointwise 'addTyVars'.
addTyVarsList :: Nat -> List STy -> List STy
addTyVarsList _ [] = []
addTyVarsList k (a : as) = addTyVars k a : addTyVarsList k as

-- | @addTyVars Zero@ is the identity on Level-0 types.
addTyVarsZero :: foreach (u :: STy) -> WfSTy sig tvCount SL0 u -> addTyVars Zero u :~: u
addTyVarsZero (STVar _) (WfSTVar _) = Refl
addTyVarsZero STUnit WfSTUnit = Refl
addTyVarsZero STBool WfSTBool = Refl
addTyVarsZero STNat WfSTNat = Refl
addTyVarsZero (STProd a b) (WfSTProd wa wb) = case addTyVarsZero a wa of
    Refl -> case addTyVarsZero b wb of Refl -> Refl
addTyVarsZero (STArr a b) (WfSTArr wa wb) = case addTyVarsZero a wa of
    Refl -> case addTyVarsZero b wb of Refl -> Refl
addTyVarsZero (STAllSize b) (WfSTAllSize wb) = case addTyVarsZero b wb of Refl -> Refl
addTyVarsZero (STLtArr _ _ b) (WfSTLtArr wb) = case addTyVarsZero b wb of Refl -> Refl
addTyVarsZero (STLeArr _ _ b) (WfSTLeArr wb) = case addTyVarsZero b wb of Refl -> Refl
addTyVarsZero (STDelayed _ b) (WfSTDelayed wb) = case addTyVarsZero b wb of Refl -> Refl
addTyVarsZero (STList _ a) (WfSTList wa) = case addTyVarsZero a wa of Refl -> Refl
addTyVarsZero (STMu _ _ as) (WfSTMu _ _ was) = case addTyVarsZeroList as was of Refl -> Refl
addTyVarsZero (STNu _ _ as) (WfSTNu _ _ was) = case addTyVarsZeroList as was of Refl -> Refl

-- | Pointwise 'addTyVarsZero'.
addTyVarsZeroList :: foreach (as :: List STy) -> WfSTys sig tvCount as -> addTyVarsList Zero as :~: as
addTyVarsZeroList [] WfSTysNil = Refl
addTyVarsZeroList (a : as) (WfSTysCons wa was) = case addTyVarsZero a wa of
    Refl -> case addTyVarsZeroList as was of Refl -> Refl

-- | One zero-cutoff type shift increments 'addTyVars' on Level-0 types.
shiftAddTyVars :: foreach (k :: Nat) (u :: STy) -> WfSTy sig tvCount SL0 u -> shiftSTyType Zero (addTyVars k u) :~: addTyVars (Succ k) u
shiftAddTyVars _ (STVar _) (WfSTVar _) = Refl
shiftAddTyVars _ STUnit WfSTUnit = Refl
shiftAddTyVars _ STBool WfSTBool = Refl
shiftAddTyVars _ STNat WfSTNat = Refl
shiftAddTyVars k (STProd a b) (WfSTProd wa wb) = case shiftAddTyVars k a wa of
    Refl -> case shiftAddTyVars k b wb of Refl -> Refl
shiftAddTyVars k (STArr a b) (WfSTArr wa wb) = case shiftAddTyVars k a wa of
    Refl -> case shiftAddTyVars k b wb of Refl -> Refl
shiftAddTyVars k (STAllSize b) (WfSTAllSize wb) = case shiftAddTyVars k b wb of Refl -> Refl
shiftAddTyVars k (STLtArr _ _ b) (WfSTLtArr wb) = case shiftAddTyVars k b wb of Refl -> Refl
shiftAddTyVars k (STLeArr _ _ b) (WfSTLeArr wb) = case shiftAddTyVars k b wb of Refl -> Refl
shiftAddTyVars k (STDelayed _ b) (WfSTDelayed wb) = case shiftAddTyVars k b wb of Refl -> Refl
shiftAddTyVars k (STList _ a) (WfSTList wa) = case shiftAddTyVars k a wa of Refl -> Refl
shiftAddTyVars k (STMu _ _ as) (WfSTMu _ _ was) = case shiftAddTyVarsList k as was of Refl -> Refl
shiftAddTyVars k (STNu _ _ as) (WfSTNu _ _ was) = case shiftAddTyVarsList k as was of Refl -> Refl

-- | Pointwise 'shiftAddTyVars'.
shiftAddTyVarsList :: foreach (k :: Nat) (as :: List STy) -> WfSTys sig tvCount as -> shiftSTysType Zero (addTyVarsList k as) :~: addTyVarsList (Succ k) as
shiftAddTyVarsList _ [] WfSTysNil = Refl
shiftAddTyVarsList k (a : as) (WfSTysCons wa was) = case shiftAddTyVars k a wa of
    Refl -> case shiftAddTyVarsList k as was of Refl -> Refl

-- | @shiftSTyTypeN k u :~: addTyVars k u@ for Level-0 types @u@.
shiftSTyTypeNEqAdd :: foreach (k :: Nat) (u :: STy) -> WfSTy sig tvCount SL0 u -> shiftSTyTypeN k u :~: addTyVars k u
shiftSTyTypeNEqAdd Zero u wfu = case addTyVarsZero u wfu of Refl -> Refl
shiftSTyTypeNEqAdd (Succ k) u wfu = case shiftSTyTypeNEqAdd k u wfu of
    Refl -> shiftAddTyVars k u wfu

-- | @instSTyTypes k ts (addTyVars k u) :~: instSTyTypes Zero ts u@ for Level-0 types @u@.
instAddTyVars :: foreach (k :: Nat) (ts :: List STy) (u :: STy) -> WfSTy sig tvCount SL0 u -> instSTyTypes k ts (addTyVars k u) :~: instSTyTypes Zero ts u
instAddTyVars k _ (STVar y) (WfSTVar _) = case subNatPlus k y of Refl -> Refl
instAddTyVars _ _ STUnit WfSTUnit = Refl
instAddTyVars _ _ STBool WfSTBool = Refl
instAddTyVars _ _ STNat WfSTNat = Refl
instAddTyVars k ts (STProd a b) (WfSTProd wa wb) = case instAddTyVars k ts a wa of
    Refl -> case instAddTyVars k ts b wb of Refl -> Refl
instAddTyVars k ts (STArr a b) (WfSTArr wa wb) = case instAddTyVars k ts a wa of
    Refl -> case instAddTyVars k ts b wb of Refl -> Refl
instAddTyVars k ts (STAllSize b) (WfSTAllSize wb) = case instAddTyVars k (shiftSTysSize Zero ts) b wb of Refl -> Refl
instAddTyVars k ts (STLtArr _ _ b) (WfSTLtArr wb) = case instAddTyVars k ts b wb of Refl -> Refl
instAddTyVars k ts (STLeArr _ _ b) (WfSTLeArr wb) = case instAddTyVars k ts b wb of Refl -> Refl
instAddTyVars k ts (STDelayed _ b) (WfSTDelayed wb) = case instAddTyVars k (shiftSTysSize Zero ts) b wb of Refl -> Refl
instAddTyVars k ts (STList _ a) (WfSTList wa) = case instAddTyVars k ts a wa of Refl -> Refl
instAddTyVars k ts (STMu _ _ as) (WfSTMu _ _ was) = case instAddTyVarsList k ts as was of Refl -> Refl
instAddTyVars k ts (STNu _ _ as) (WfSTNu _ _ was) = case instAddTyVarsList k ts as was of Refl -> Refl

-- | Pointwise 'instAddTyVars'.
instAddTyVarsList :: foreach (k :: Nat) (ts :: List STy) (as :: List STy) -> WfSTys sig tvCount as -> instSTysTypes k ts (addTyVarsList k as) :~: instSTysTypes Zero ts as
instAddTyVarsList _ _ [] WfSTysNil = Refl
instAddTyVarsList k ts (a : as) (WfSTysCons wa was) = case instAddTyVars k ts a wa of
    Refl -> case instAddTyVarsList k ts as was of Refl -> Refl

-- | Size shifting commutes with type-variable shifting on 'STy'.
shiftSizeShiftType :: foreach (c :: Nat) (d :: Nat) (u :: STy) -> shiftSTySize c (shiftSTyType d u) :~: shiftSTyType d (shiftSTySize c u)
shiftSizeShiftType _ _ (STVar _) = Refl
shiftSizeShiftType _ _ STUnit = Refl
shiftSizeShiftType _ _ STBool = Refl
shiftSizeShiftType _ _ STNat = Refl
shiftSizeShiftType c d (STProd a b) = case shiftSizeShiftType c d a of
    Refl -> case shiftSizeShiftType c d b of Refl -> Refl
shiftSizeShiftType c d (STArr a b) = case shiftSizeShiftType c d a of
    Refl -> case shiftSizeShiftType c d b of Refl -> Refl
shiftSizeShiftType c d (STAllSize b) = case shiftSizeShiftType (Succ c) d b of Refl -> Refl
shiftSizeShiftType c d (STLtArr _ _ b) = case shiftSizeShiftType c d b of Refl -> Refl
shiftSizeShiftType c d (STLeArr _ _ b) = case shiftSizeShiftType c d b of Refl -> Refl
shiftSizeShiftType c d (STDelayed _ b) = case shiftSizeShiftType (Succ c) d b of Refl -> Refl
shiftSizeShiftType c d (STList _ a) = case shiftSizeShiftType c d a of Refl -> Refl
shiftSizeShiftType c d (STMu _ _ as) = case shiftSizeShiftTypes c d as of Refl -> Refl
shiftSizeShiftType c d (STNu _ _ as) = case shiftSizeShiftTypes c d as of Refl -> Refl
shiftSizeShiftType c d (STAllType b) = case shiftSizeShiftType c (Succ d) b of Refl -> Refl

-- | Pointwise 'shiftSizeShiftType'.
shiftSizeShiftTypes :: foreach (c :: Nat) (d :: Nat) (as :: List STy) -> shiftSTysSize c (shiftSTysType d as) :~: shiftSTysType d (shiftSTysSize c as)
shiftSizeShiftTypes _ _ [] = Refl
shiftSizeShiftTypes c d (a : as) = case shiftSizeShiftType c d a of
    Refl -> case shiftSizeShiftTypes c d as of Refl -> Refl

-- | Size shifting commutes with 'shiftSTyTypeN'.
shiftSizeShiftTypeN :: foreach (c :: Nat) (k :: Nat) (u :: STy) -> shiftSTySize c (shiftSTyTypeN k u) :~: shiftSTyTypeN k (shiftSTySize c u)
shiftSizeShiftTypeN _ Zero _ = Refl
shiftSizeShiftTypeN c (Succ k) u = case shiftSizeShiftType c Zero (shiftSTyTypeN k u) of
    Refl -> case shiftSizeShiftTypeN c k u of Refl -> Refl

-- | Helper: @instSTyTypes k ts (substSTyType k (shiftSTyTypeN k u) b) :~: instSTyTypes k (instSTyTypes Zero ts u : ts) b@.
substInstSTyTypesClosed ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (b :: STy) ->
    WfSTy sig tvCount SL0 u ->
    instSTyTypes k ts (substSTyType k (shiftSTyTypeN k u) b) :~: instSTyTypes k (instSTyTypes Zero ts u : ts) b
substInstSTyTypesClosed k u ts (STVar x) wfu = case tri x k of
    TriLt ltXK -> case thickLt k x ltXK of
        Refl -> case subNatLt k x ltXK of Refl -> Refl
    TriEq Refl -> case thickEq k of
        Refl -> case subNatEq k of
            Refl -> case shiftSTyTypeNEqAdd k u wfu of
                Refl -> instAddTyVars k ts u wfu
    TriGt m Refl leKM -> case thickGt k m leKM of
        Refl -> case subNatGe k m leKM of
            MkSubNatGeSimple _ eq eqS -> case eq of
                Refl -> case eqS of Refl -> Refl
substInstSTyTypesClosed _ _ _ STUnit _ = Refl
substInstSTyTypesClosed _ _ _ STBool _ = Refl
substInstSTyTypesClosed _ _ _ STNat _ = Refl
substInstSTyTypesClosed k u ts (STProd a b) wfu =
    case substInstSTyTypesClosed k u ts a wfu of
        Refl -> case substInstSTyTypesClosed k u ts b wfu of Refl -> Refl
substInstSTyTypesClosed k u ts (STArr a b) wfu =
    case substInstSTyTypesClosed k u ts a wfu of
        Refl -> case substInstSTyTypesClosed k u ts b wfu of Refl -> Refl
substInstSTyTypesClosed k u ts (STAllSize b) wfu =
    case shiftSizeShiftTypeN Zero k u of
        Refl -> case shiftSizeInstSTyTypes Zero Zero ts u of
            Refl -> case substInstSTyTypesClosed k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b (wfShiftSTySize Zero wfu) of Refl -> Refl
substInstSTyTypesClosed k u ts (STLtArr _ _ b) wfu =
    case substInstSTyTypesClosed k u ts b wfu of Refl -> Refl
substInstSTyTypesClosed k u ts (STLeArr _ _ b) wfu =
    case substInstSTyTypesClosed k u ts b wfu of Refl -> Refl
substInstSTyTypesClosed k u ts (STDelayed _ b) wfu =
    case shiftSizeShiftTypeN Zero k u of
        Refl -> case shiftSizeInstSTyTypes Zero Zero ts u of
            Refl -> case substInstSTyTypesClosed k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b (wfShiftSTySize Zero wfu) of Refl -> Refl
substInstSTyTypesClosed k u ts (STList _ a) wfu =
    case substInstSTyTypesClosed k u ts a wfu of Refl -> Refl
substInstSTyTypesClosed k u ts (STMu _ _ as) wfu =
    case substInstSTysTypesClosed k u ts as wfu of Refl -> Refl
substInstSTyTypesClosed k u ts (STNu _ _ as) wfu =
    case substInstSTysTypesClosed k u ts as wfu of Refl -> Refl
substInstSTyTypesClosed k u ts (STAllType b) wfu =
    case substInstSTyTypesClosed (Succ k) u ts b wfu of Refl -> Refl

-- | Pointwise 'substInstSTyTypesClosed'.
substInstSTysTypesClosed ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (as :: List STy) ->
    WfSTy sig tvCount SL0 u ->
    instSTysTypes k ts (substSTysType k (shiftSTyTypeN k u) as) :~: instSTysTypes k (instSTyTypes Zero ts u : ts) as
substInstSTysTypesClosed _ _ _ [] _ = Refl
substInstSTysTypesClosed k u ts (a : as) wfu =
    case substInstSTyTypesClosed k u ts a wfu of
        Refl -> case substInstSTysTypesClosed k u ts as wfu of Refl -> Refl

-- | Fold non-existential inductive constructor fields from pre-evaluated 'Red0List' at path @p@.
foldMuNoEx ::
    forall p sig d arity n rho sub.
    foreach (ts :: List STy) (args :: List STy) (args' :: List STy) (s :: ExtSizeExpr) (es :: List SExpr) (fs :: List STy) ->
    args' :~: instSTysTypes Zero ts args ->
    lenSTys args :~: arity ->
    MuFieldsOk sig d arity False fs ->
    BinSub (Red0Bin sig (MuDeclTree sig d args')) p :~: Red0Bin sig (muFieldsTree d False args' fs) ->
    Red0List sig ts rho es (instConFields False args s Size0 fs) sub ->
    InterpMuFields
        (Red0Bin sig (MuDeclTree sig d args'))
        d
        (MuDeclCodes sig d)
        n
        Zero
        p
        (muFieldsCodes d False fs)
        rho
        (parSubstSExprs sub es)
foldMuNoEx _ _ _ _ [] [] Refl _ MFsNil _ R0LNil = IMFsNil
foldMuNoEx ts args args' s (_ : es) (f : fs) Refl eqLen (MFsCons (MFBase pf) mfs) Refl (R0LCons re res) =
    case instTypesInstPos Zero ts Zero args s eqLen pf of
        Refl -> case posZeroIgnoreS args' s pf of
            Refl ->
                IMFsCons
                    (IMBaseNoEx re)
                    (foldMuNoEx @(BPR p) ts args args' s es fs Refl eqLen mfs Refl res)

-- | Fold existential inductive constructor fields from pre-evaluated 'Red0List' at path @p@.
foldMuEx ::
    forall p arity cons sub.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (ts :: List STy) (rho :: SizeEnv) (d :: Nat) (args :: List STy) (args' :: List STy) (s :: ExtSizeExpr) (j :: SizeExpr) (es :: List SExpr) (fs :: List STy) ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    args' :~: instSTysTypes Zero ts args ->
    lenSTys args :~: arity ->
    lenSTys args' :~: arity ->
    WfSTys sig Zero args' ->
    foreach (m :: Nat) (n :: Nat) ->
    m :~: evalSize rho j ->
    LTNat m n ->
    MuFieldsOk sig d arity True fs ->
    BinSub (Red0Bin sig (MuDeclTree sig d args')) p :~: Red0Bin sig (muFieldsTree d True args' fs) ->
    Red0List sig ts rho es (instConFields True args s j fs) sub ->
    InterpMuFields
        (Red0Bin sig (MuDeclTree sig d args'))
        d
        (MuDeclCodes sig d)
        n
        m
        p
        (muFieldsCodes d True fs)
        rho
        (parSubstSExprs sub es)
foldMuEx _ _ _ _ _ _ _ _ _ [] [] _ Refl _ _ _ _ _ Refl _ MFsNil _ R0LNil = IMFsNil
foldMuEx sig ws ts rho d args args' s j (_ : es) (f : fs) ld Refl eqLen eqLen' was' _ n Refl lt (MFsCons mf mfs) Refl (R0LCons re res) =
    case instTypesInstConMu ts True args s j (f : []) eqLen (MFsCons mf MFsNil) of
        Refl -> case muFieldIgnoreS args' (shiftExtSize Zero s) eqLen' mf of
            Refl ->
                IMFsCons
                    ( toInterpMuEx
                        @(BPL p)
                        sig
                        ws
                        d
                        args'
                        ld
                        eqLen'
                        was'
                        n
                        (evalSize rho j)
                        rho
                        f
                        lt
                        mf
                        Refl
                        ( red0SubstBwd
                            sig
                            ws
                            (instSTyParams (Succ Zero) (shiftSTysSize Zero args') (EFin Size0) f)
                            (wfMuField args' eqLen' was' ld mf)
                            Zero
                            j
                            rho
                            re
                        )
                    )
                    (foldMuEx @(BPR p) sig ws ts rho d args args' s j es fs ld Refl eqLen eqLen' was' (evalSize rho j) n Refl lt mfs Refl res)

-- | Eliminate a 'MuValFin' scrutinee in 'STyCaseMu' using pre-evaluated 'SAltsRed'.
elimMu ::
    forall scrut arity cons.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (ts :: List STy) (lvl :: SLevel) (d :: Nat) (s :: ExtSizeExpr) (args :: List STy) (alts :: List SExpr) (r :: STy) (n :: Nat) (rho :: SizeEnv) (sub :: SSub) ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    lenSTys (instSTysTypes Zero ts args) :~: arity ->
    WfSTys sig Zero (instSTysTypes Zero ts args) ->
    WfSTy sig Zero lvl (instSTyTypes Zero ts r) ->
    WfSCons sig InductiveDecl d arity cons ->
    SAltsRed sig ts lvl args s cons alts r rho sub ->
    (forall (m0 :: Nat). LTNat m0 n -> NatInfLT m0 (evalExtSize rho s)) ->
    MuValFin (Red0Bin sig (MuDeclTree sig d (instSTysTypes Zero ts args))) d (MuDeclCodes sig d) n rho (parSubstSExpr sub scrut) ->
    RedAt sig lvl rho (instSTyTypes Zero ts r) (SECase (parSubstSExpr sub scrut) (parSubstSExprs sub alts))
elimMu sig _ ts lvl d s args alts r _ rho sub ld eqLen _ _ _ wfCons ralts _ (MkMuValFinNoEx _ _ es lp st fs) =
    case lookupDeclConsEq ld of
        Refl -> case lookupPathToConMu @sig @d @(instSTysTypes Zero ts args) @(Red0Bin sig (MuDeclTree sig d (instSTysTypes Zero ts args))) @BPHere (lookupDeclCons sig d) lp Refl of
            MkLookupPathConMu conFs lc eqSub Refl -> case lookupWfSCon lc wfCons of
                WfSMuCon mfs -> case lookupSAltsRed alts lc ralts of
                    MkAltRedLookup alt la rAlt ->
                        case instTypesConAltMu ts args s False conFs r eqLen mfs of
                            Refl ->
                                redAtExpand
                                    @sig
                                    @rho
                                    lvl
                                    (instSTyTypes Zero ts r)
                                    (sStepsTrans (sStepsCaseScrut st) (sStepsSingle (SSCaseBeta (lookupParSubstSExprs sub la))))
                                    ( applyMuNoEx
                                        @sig
                                        lvl
                                        (instSTysTypes Zero ts args)
                                        s
                                        (instSTyTypes Zero ts r)
                                        (parSubstSExpr sub alt)
                                        es
                                        conFs
                                        mfs
                                        eqSub
                                        rAlt
                                        fs
                                    )
elimMu sig ws ts lvl d s args alts r n rho sub ld eqLen eqLen' was' wfr' wfCons ralts mkLt (MkMuValFinEx _ _ m es lp lt st fs) =
    case lookupDeclConsEq ld of
        Refl -> case lookupPathToConMu @sig @d @(instSTysTypes Zero ts args) @(Red0Bin sig (MuDeclTree sig d (instSTysTypes Zero ts args))) @BPHere (lookupDeclCons sig d) lp Refl of
            MkLookupPathConMu conFs lc eqSub Refl -> case lookupWfSCon lc wfCons of
                WfSMuCon mfs -> case lookupSAltsRed alts lc ralts of
                    MkAltRedLookup alt la rAlt ->
                        let args' = instSTysTypes Zero ts args
                            ltExt = mkLt lt
                         in case instTypesConAltMu ts args s True conFs r eqLen mfs of
                                Refl -> case evalExtSizeShift Zero m rho s of
                                    Refl ->
                                        redAtExpand
                                            @sig
                                            @rho
                                            lvl
                                            (instSTyTypes Zero ts r)
                                            (sStepsTrans (sStepsCaseScrut st) (sStepsSingle (SSCaseBeta (lookupParSubstSExprs sub la))))
                                            ( redAtShiftBwd
                                                @(sApplyFields (SELtApp (SESApp (parSubstSExpr sub alt))) es)
                                                sig
                                                ws
                                                lvl
                                                (instSTyTypes Zero ts r)
                                                wfr'
                                                Zero
                                                m
                                                rho
                                                ( applyMuEx
                                                    sig
                                                    ws
                                                    lvl
                                                    d
                                                    args'
                                                    s
                                                    (instSTyTypes Zero ts r)
                                                    ld
                                                    eqLen'
                                                    was'
                                                    n
                                                    m
                                                    rho
                                                    (SELtApp (SESApp (parSubstSExpr sub alt)))
                                                    es
                                                    conFs
                                                    mfs
                                                    eqSub
                                                    ( redAtLtApp
                                                        @sig
                                                        @(m : rho)
                                                        @(SVar Zero)
                                                        @(shiftExtSize Zero s)
                                                        @(sFunTys (instConFields True (shiftSTysSize Zero (instSTysTypes Zero ts args)) (shiftExtSize Zero s) (SVar Zero) conFs) (shiftSTySize Zero (instSTyTypes Zero ts r)))
                                                        @(SESApp (parSubstSExpr sub alt))
                                                        lvl
                                                        ( redAtSApp
                                                            @sig
                                                            @rho
                                                            @(STLtArr (SVar Zero) (shiftExtSize Zero s) (sFunTys (instConFields True (shiftSTysSize Zero (instSTysTypes Zero ts args)) (shiftExtSize Zero s) (SVar Zero) conFs) (shiftSTySize Zero (instSTyTypes Zero ts r))))
                                                            @(parSubstSExpr sub alt)
                                                            lvl
                                                            m
                                                            rAlt
                                                        )
                                                        ltExt
                                                    )
                                                    fs
                                                )
                                            )

-- | Apply a non-existential inductive case alternative to its 'InterpMuFields' at path @p@.
applyMuNoEx ::
    forall sig d arity root cons n p rho.
    foreach (lvl :: SLevel) (args :: List STy) (s :: ExtSizeExpr) (r :: STy) (alt :: SExpr) (es :: List SExpr) (fs :: List STy) ->
    MuFieldsOk sig d arity False fs ->
    BinSub root p :~: Red0Bin sig (muFieldsTree d False args fs) ->
    RedAt sig lvl rho (sFunTys (instConFields False args s Size0 fs) r) alt ->
    InterpMuFields root d cons n Zero p (muFieldsCodes d False fs) rho es ->
    RedAt sig lvl rho r (sApplyFields alt es)
applyMuNoEx _ _ _ _ _ [] [] MFsNil _ rAlt IMFsNil = rAlt
applyMuNoEx lvl args s r alt (e : es) (f : fs) (MFsCons (MFBase pf) mfs) Refl rAlt (IMFsCons (IMBaseNoEx rf) rest) =
    case posZeroIgnoreS args s pf of
        Refl ->
            applyMuNoEx
                @sig
                @d
                @arity
                @root
                @cons
                @n
                @(BPR p)
                lvl
                args
                s
                r
                (SEApp alt e)
                es
                fs
                mfs
                Refl
                (redAtApp @sig @rho @(instSTyParams Zero args s f) @(sFunTys (instConFields False args s Size0 fs) r) @alt lvl e rAlt rf)
                rest

-- | Apply an existential inductive case alternative to its 'InterpMuFields' at path @p@.
applyMuEx ::
    forall p arity cons.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (lvl :: SLevel) (d :: Nat) (args :: List STy) (s :: ExtSizeExpr) (r :: STy) ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (n :: Nat) (m :: Nat) (rho :: SizeEnv) (alt :: SExpr) (es :: List SExpr) (fs :: List STy) ->
    MuFieldsOk sig d arity True fs ->
    BinSub (Red0Bin sig (MuDeclTree sig d args)) p :~: Red0Bin sig (muFieldsTree d True args fs) ->
    RedAt sig lvl (m : rho) (sFunTys (instConFields True (shiftSTysSize Zero args) (shiftExtSize Zero s) (SVar Zero) fs) (shiftSTySize Zero r)) alt ->
    InterpMuFields (Red0Bin sig (MuDeclTree sig d args)) d (MuDeclCodes sig d) n m p (muFieldsCodes d True fs) rho es ->
    RedAt sig lvl (m : rho) (shiftSTySize Zero r) (sApplyFields alt es)
applyMuEx _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] [] MFsNil _ rAlt IMFsNil = rAlt
applyMuEx sig ws lvl d args s r ld eqLen was n m rho alt (e : es) (f : fs) (MFsCons mf mfs) Refl rAlt (IMFsCons im rest) =
    let rf = fromInterpMuEx @(BPL p) sig ws d args ld eqLen was n m rho f mf Refl im
     in case lenShiftSTysSizeRaw Zero args of
            Refl -> case muFieldIgnoreS (shiftSTysSize Zero args) (shiftExtSize Zero (shiftExtSize Zero s)) eqLen mf of
                Refl -> case muFieldConAltEq args eqLen mf of
                    Refl ->
                        applyMuEx
                            @(BPR p)
                            sig
                            ws
                            lvl
                            d
                            args
                            s
                            r
                            ld
                            eqLen
                            was
                            n
                            m
                            rho
                            (SEApp alt e)
                            es
                            fs
                            mfs
                            Refl
                            ( redAtApp
                                @sig
                                @(m : rho)
                                @(substSTySize Zero (SVar Zero) (instSTyParams (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (shiftExtSize Zero (shiftExtSize Zero s)) f))
                                @(sFunTys (instConFields True (shiftSTysSize Zero args) (shiftExtSize Zero s) (SVar Zero) fs) (shiftSTySize Zero r))
                                @alt
                                lvl
                                e
                                rAlt
                                rf
                            )
                            rest

-- | Fold coinductive constructor fields at finite size @s = EFin i@ from 'Red0List' at path @p@.
foldNuFin ::
    forall p arity cons sub.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (ts :: List STy) (rho :: SizeEnv) (d :: Nat) (args :: List STy) (args' :: List STy) (i :: SizeExpr) (es :: List SExpr) (fs :: List STy) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    args' :~: instSTysTypes Zero ts args ->
    lenSTys args :~: arity ->
    lenSTys args' :~: arity ->
    WfSTys sig Zero args' ->
    NuFieldsOk sig d arity fs ->
    BinSub (Red0Bin sig (NuDeclTree sig d args')) p :~: Red0Bin sig (nuFieldsTree args' fs) ->
    Red0List sig ts rho es (instConFields False args (EFin i) Size0 fs) sub ->
    InterpNuFields
        (Red0Bin sig (NuDeclTree sig d args'))
        d
        (NuDeclCodes sig d)
        (evalSize rho i)
        p
        (nuFieldsCodes fs)
        rho
        (parSubstSExprs sub es)
foldNuFin _ _ _ _ _ _ _ _ [] [] _ Refl _ _ _ NFsNil _ R0LNil = INFsNil
foldNuFin sig ws ts rho d args args' i (_ : es) (f : fs) ld Refl eqLen eqLen' was' (NFsCons nf nfs) Refl (R0LCons re res) =
    case instTypesInstNuField Zero ts args (EFin i) eqLen nf of
        Refl ->
            INFsCons
                (toInterpNuFin @(BPL p) sig ws d args' i ld eqLen' was' rho f nf Refl re)
                (foldNuFin @(BPR p) sig ws ts rho d args args' i es fs ld Refl eqLen eqLen' was' nfs Refl res)

-- | Fold coinductive constructor fields at limit size @s = EInfty@ from 'Red0List' at path @p@.
foldNuInfty ::
    forall p arity cons sub.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (ts :: List STy) (rho :: SizeEnv) (d :: Nat) (args :: List STy) (args' :: List STy) (es :: List SExpr) (fs :: List STy) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    args' :~: instSTysTypes Zero ts args ->
    lenSTys args :~: arity ->
    lenSTys args' :~: arity ->
    WfSTys sig Zero args' ->
    foreach (n :: Nat) ->
    NuFieldsOk sig d arity fs ->
    BinSub (Red0Bin sig (NuDeclTree sig d args')) p :~: Red0Bin sig (nuFieldsTree args' fs) ->
    Red0List sig ts rho es (instConFields False args EInfty Size0 fs) sub ->
    InterpNuFields
        (Red0Bin sig (NuDeclTree sig d args'))
        d
        (NuDeclCodes sig d)
        n
        p
        (nuFieldsCodes fs)
        rho
        (parSubstSExprs sub es)
foldNuInfty _ _ _ _ _ _ _ [] [] _ Refl _ _ _ _ NFsNil _ R0LNil = INFsNil
foldNuInfty sig ws ts rho d args args' (_ : es) (f : fs) ld Refl eqLen eqLen' was' n (NFsCons nf nfs) Refl (R0LCons re res) =
    case instTypesInstNuField Zero ts args EInfty eqLen nf of
        Refl ->
            INFsCons
                (toInterpNuInfty @(BPL p) sig ws d args' ld eqLen' was' n rho f nf Refl re)
                (foldNuInfty @(BPR p) sig ws ts rho d args args' es fs ld Refl eqLen eqLen' was' n nfs Refl res)

-- | Eliminate a 'NuValOrd' scrutinee in 'STyCaseNu' using pre-evaluated 'SAltsRed'.
elimNu ::
    forall scrut arity cons.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (ts :: List STy) (lvl :: SLevel) (d :: Nat) (s :: ExtSizeExpr) (args :: List STy) (alts :: List SExpr) (r :: STy) (rho :: SizeEnv) (sub :: SSub) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    lenSTys (instSTysTypes Zero ts args) :~: arity ->
    WfSTys sig Zero (instSTysTypes Zero ts args) ->
    WfSCons sig CoinductiveDecl d arity cons ->
    SAltsRed sig ts lvl args s cons alts r rho sub ->
    NuValOrd (Red0Bin sig (NuDeclTree sig d (instSTysTypes Zero ts args))) d (NuDeclCodes sig d) (evalExtSize rho s) rho (parSubstSExpr sub scrut) ->
    RedAt sig lvl rho (instSTyTypes Zero ts r) (SECase (parSubstSExpr sub scrut) (parSubstSExprs sub alts))
elimNu sig ws ts lvl d (EFin i) args alts r rho sub ld eqLen eqLen' was' wfCons ralts (NuFin (MkNuValFin _ _ es lp st fs)) =
    case lookupDeclConsEq ld of
        Refl -> case lookupPathToConNu @sig @(instSTysTypes Zero ts args) @(Red0Bin sig (NuDeclTree sig d (instSTysTypes Zero ts args))) @BPHere (lookupDeclCons sig d) wfCons lp Refl of
            MkLookupPathConNu conFs lc eqSub Refl -> case lookupWfSCon lc wfCons of
                WfSNuCon nfs -> case lookupSAltsRed alts lc ralts of
                    MkAltRedLookup alt la rAlt ->
                        let args' = instSTysTypes Zero ts args
                         in case instTypesConAltNu ts args (EFin i) conFs r eqLen nfs of
                                Refl ->
                                    redAtExpand
                                        @sig
                                        @rho
                                        lvl
                                        (instSTyTypes Zero ts r)
                                        (sStepsTrans (sStepsCaseScrut st) (sStepsSingle (SSCaseBeta (lookupParSubstSExprs sub la))))
                                        ( applyNuFin
                                            sig
                                            ws
                                            lvl
                                            d
                                            args'
                                            i
                                            (instSTyTypes Zero ts r)
                                            ld
                                            eqLen'
                                            was'
                                            rho
                                            (parSubstSExpr sub alt)
                                            es
                                            conFs
                                            nfs
                                            eqSub
                                            rAlt
                                            fs
                                        )
elimNu sig ws ts lvl d EInfty args alts r rho sub ld eqLen eqLen' was' wfCons ralts (NuInfty fn) =
    case lookupDeclConsEq ld of
        Refl -> case fn Zero of
            MkNuValFin _ _ es lp0 st0 _ -> case lookupPathToConNu @sig @(instSTysTypes Zero ts args) @(Red0Bin sig (NuDeclTree sig d (instSTysTypes Zero ts args))) @BPHere (lookupDeclCons sig d) wfCons lp0 Refl of
                MkLookupPathConNu conFs lc eqSub Refl -> case lookupWfSCon lc wfCons of
                    WfSNuCon nfs -> case lookupSAltsRed alts lc ralts of
                        MkAltRedLookup alt la rAlt ->
                            let args' = instSTysTypes Zero ts args
                             in case instTypesConAltNu ts args EInfty conFs r eqLen nfs of
                                    Refl ->
                                        redAtExpand
                                            @sig
                                            @rho
                                            lvl
                                            (instSTyTypes Zero ts r)
                                            (sStepsTrans (sStepsCaseScrut st0) (sStepsSingle (SSCaseBeta (lookupParSubstSExprs sub la))))
                                            ( applyNuInfty
                                                sig
                                                ws
                                                lvl
                                                d
                                                args'
                                                (instSTyTypes Zero ts r)
                                                ld
                                                eqLen'
                                                was'
                                                rho
                                                (parSubstSExpr sub alt)
                                                es
                                                conFs
                                                nfs
                                                eqSub
                                                rAlt
                                                ( \n -> case fn n of
                                                    MkNuValFin _ _ _ lpn stn fsn ->
                                                        case sStepsUniqueValue st0 SVCon stn SVCon of
                                                            Refl -> case lookupPathUnique lp0 lpn of
                                                                (Refl, Refl) -> fsn
                                                )
                                            )

-- | Apply a finite coinductive case alternative to its 'InterpNuFields' at path @p@.
applyNuFin ::
    forall p arity cons.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (lvl :: SLevel) (d :: Nat) (args :: List STy) (i :: SizeExpr) (r :: STy) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (rho :: SizeEnv) (alt :: SExpr) (es :: List SExpr) (fs :: List STy) ->
    NuFieldsOk sig d arity fs ->
    BinSub (Red0Bin sig (NuDeclTree sig d args)) p :~: Red0Bin sig (nuFieldsTree args fs) ->
    RedAt sig lvl rho (sFunTys (instConFields False args (EFin i) Size0 fs) r) alt ->
    InterpNuFields (Red0Bin sig (NuDeclTree sig d args)) d (NuDeclCodes sig d) (evalSize rho i) p (nuFieldsCodes fs) rho es ->
    RedAt sig lvl rho r (sApplyFields alt es)
applyNuFin _ _ _ _ _ _ _ _ _ _ _ _ [] [] NFsNil _ rAlt INFsNil = rAlt
applyNuFin sig ws lvl d args i r ld eqLen was rho alt (e : es) (f : fs) (NFsCons nf nfs) Refl rAlt (INFsCons rf rest) =
    applyNuFin
        @(BPR p)
        sig
        ws
        lvl
        d
        args
        i
        r
        ld
        eqLen
        was
        rho
        (SEApp alt e)
        es
        fs
        nfs
        Refl
        (redAtApp @sig @rho @(instSTyParams Zero args (EFin i) f) @(sFunTys (instConFields False args (EFin i) Size0 fs) r) @alt lvl e rAlt (fromInterpNuFin @(BPL p) sig ws d args i ld eqLen was rho f nf Refl rf))
        rest

-- | Apply a limit coinductive case alternative to a family of 'InterpNuFields' at path @p@.
applyNuInfty ::
    forall p arity cons.
    foreach (sig :: SSig) ->
    WfSizedSig sig ->
    foreach (lvl :: SLevel) (d :: Nat) (args :: List STy) (r :: STy) ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    foreach (rho :: SizeEnv) (alt :: SExpr) (es :: List SExpr) (fs :: List STy) ->
    NuFieldsOk sig d arity fs ->
    BinSub (Red0Bin sig (NuDeclTree sig d args)) p :~: Red0Bin sig (nuFieldsTree args fs) ->
    RedAt sig lvl rho (sFunTys (instConFields False args EInfty Size0 fs) r) alt ->
    ( foreach (n :: Nat) ->
      InterpNuFields (Red0Bin sig (NuDeclTree sig d args)) d (NuDeclCodes sig d) n p (nuFieldsCodes fs) rho es
    ) ->
    RedAt sig lvl rho r (sApplyFields alt es)
applyNuInfty _ _ _ _ _ _ _ _ _ _ _ [] [] NFsNil _ rAlt _ = rAlt
applyNuInfty _ _ _ _ _ _ _ _ _ _ _ (_ : _) [] NFsNil _ _ fnAll = case fnAll Zero of {}
applyNuInfty _ _ _ _ _ _ _ _ _ _ _ [] (_ : _) (NFsCons _ _) _ _ fnAll = case fnAll Zero of {}
applyNuInfty sig ws lvl d args r ld eqLen was rho alt (e : es) (f : fs) (NFsCons nf nfs) Refl rAlt fnAll =
    case fnAll Zero of
        INFsCons _ _ ->
            applyNuInfty
                @(BPR p)
                sig
                ws
                lvl
                d
                args
                r
                ld
                eqLen
                was
                rho
                (SEApp alt e)
                es
                fs
                nfs
                Refl
                ( redAtApp
                    @sig
                    @rho
                    @(instSTyParams Zero args EInfty f)
                    @(sFunTys (instConFields False args EInfty Size0 fs) r)
                    @alt
                    lvl
                    e
                    rAlt
                    (fromInterpNuInfty @(BPL p) sig ws d args ld eqLen was rho f nf Refl (\n -> case fnAll n of INFsCons x _ -> x))
                )
                (\n -> case fnAll n of INFsCons _ xs -> xs)

--------------------------------------------------------------------------------
-- Exported first-order normalization, canonical forms, and stream observation
--------------------------------------------------------------------------------

-- | Weak-head normalization for every closed well-typed sized expression.
sizedNormalize ::
    foreach (sig :: SSig) (lvl :: SLevel) (e :: SExpr) (a :: STy) ->
    WfSizedSig sig ->
    SHasType sig [] Zero [] lvl e a ->
    SNormalizes e
sizedNormalize sig lvl e a ws d =
    let wfA = shasTypeWf Zero [] lvl a WfCtxNil d
     in case parSubstIdAt Zero e of
            Refl -> case instSTyTypesNil Zero a wfA of
                Refl -> redAtNorm @sig @[] @e lvl a (fundamental sig ws [] Zero [] [] lvl e a [] SSubId TSNil SEONil SEnvNil d)

-- | Runtime normalization of the erased 'RTerm' (via exact 'Typing.eraseSSteps' simulation).
sizedNormalizeRuntime ::
    foreach (sig :: SSig) (lvl :: SLevel) (e :: SExpr) (a :: STy) ->
    WfSizedSig sig ->
    SHasType sig [] Zero [] lvl e a ->
    SRNormalizes (eraseSExpr e)
sizedNormalizeRuntime sig lvl e a ws d = case sizedNormalize sig lvl e a ws d of
    MkSNormalizes v st val -> MkSRNormalizes (eraseSExpr v) (eraseSSteps e v st) (eraseSValue v val)

-- | Call-by-need normalization of the erased 'RTerm' (via 'DHCore.Dep.EraseThm.CallByNeed.Adequacy.needCompleteDirect').
sizedNormalizeNeed ::
    foreach (sig :: SSig) (lvl :: SLevel) (e :: SExpr) (a :: STy) ->
    WfSizedSig sig ->
    SHasType sig [] Zero [] lvl e a ->
    SNeedNormalizes (eraseSExpr e)
sizedNormalizeNeed sig lvl e a ws d = case sizedNormalizeRuntime sig lvl e a ws d of
    MkSRNormalizes rv rst rval -> MkSNeedNormalizes rv rst rval (needCompleteDirect (eraseSExpr e) rv rst rval)

-- | Extract 'Red0' from 'RedAt' at any 'SLevel' when the type is well-formed at 'SL0'.
redAtToRed0 :: forall sig rho t e. foreach (lvl :: SLevel) -> WfSTy sig Zero SL0 t -> RedAt sig lvl rho t e -> Red0 sig t rho e
redAtToRed0 SL0 _ r0 = r0
redAtToRed0 SL1 wf0 r1 = red1ToRed0 wf0 r1

-- | Recover 'SL0' well-formedness from 'SL1' well-formedness for 'SL0'-headed types.
wf0From1Mu :: WfSTy sig Zero lvl (STMu d s args) -> WfSTy sig Zero SL0 (STMu d s args)
wf0From1Mu w@(WfSTMu _ _ _) = w
wf0From1Mu (WfST0To1 w) = w

wf0From1List :: WfSTy sig Zero lvl (STList s a) -> WfSTy sig Zero SL0 (STList s a)
wf0From1List w@(WfSTList _) = w
wf0From1List (WfST0To1 w) = w

wf0From1Nu :: WfSTy sig Zero lvl (STNu d s args) -> WfSTy sig Zero SL0 (STNu d s args)
wf0From1Nu w@(WfSTNu _ _ _) = w
wf0From1Nu (WfST0To1 w) = w

-- | Canonical form theorem for closed sized inductive values (at both 'SL0' and 'SL1').
sizedCanonicalMu ::
    foreach (sig :: SSig) (lvl :: SLevel) (d :: Nat) (cons :: List SConSpec) (s :: ExtSizeExpr) (args :: List STy) (e :: SExpr) ->
    WfSizedSig sig ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    SHasType sig [] Zero [] lvl e (STMu d s args) ->
    SCanonicalMu d cons e
sizedCanonicalMu sig lvl d cons s args e ws ld deriv =
    let wf0 = wf0From1Mu (shasTypeWf Zero [] lvl (STMu d s args) WfCtxNil deriv)
     in case parSubstIdAt Zero e of
            Refl -> case instSTyTypesNil Zero (STMu d s args) wf0 of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case redAtToRed0 @sig @[] @(STMu d s args) @e lvl wf0 (fundamental sig ws [] Zero [] [] lvl e (STMu d s args) [] SSubId TSNil SEONil SEnvNil deriv) of
                        MkMuVal (MuFin (MkMuValFinNoEx c _ es lp st _)) -> case lookupPathToConMu @sig @d @args @(Red0Bin sig (MuDeclTree sig d args)) @BPHere cons lp Refl of
                            MkLookupPathConMu fs lc _ Refl -> MkSCanonicalMu c False fs es lc st
                        MkMuVal (MuFin (MkMuValFinEx c _ _ es lp _ st _)) -> case lookupPathToConMu @sig @d @args @(Red0Bin sig (MuDeclTree sig d args)) @BPHere cons lp Refl of
                            MkLookupPathConMu fs lc _ Refl -> MkSCanonicalMu c True fs es lc st
                        MkMuVal (MuInfty _ (MkMuValFinNoEx c _ es lp st _)) -> case lookupPathToConMu @sig @d @args @(Red0Bin sig (MuDeclTree sig d args)) @BPHere cons lp Refl of
                            MkLookupPathConMu fs lc _ Refl -> MkSCanonicalMu c False fs es lc st
                        MkMuVal (MuInfty _ (MkMuValFinEx c _ _ es lp _ st _)) -> case lookupPathToConMu @sig @d @args @(Red0Bin sig (MuDeclTree sig d args)) @BPHere cons lp Refl of
                            MkLookupPathConMu fs lc _ Refl -> MkSCanonicalMu c True fs es lc st

-- | Canonical form theorem for closed built-in sized lists (at both 'SL0' and 'SL1').
sizedCanonicalList ::
    foreach (sig :: SSig) (lvl :: SLevel) (s :: ExtSizeExpr) (a :: STy) (e :: SExpr) ->
    WfSizedSig sig ->
    SHasType sig [] Zero [] lvl e (STList s a) ->
    SCanonicalList e
sizedCanonicalList sig lvl s a e ws deriv =
    let wf0 = wf0From1List (shasTypeWf Zero [] lvl (STList s a) WfCtxNil deriv)
     in case parSubstIdAt Zero e of
            Refl -> case instSTyTypesNil Zero (STList s a) wf0 of
                Refl -> case redAtToRed0 @sig @[] @(STList s a) @e lvl wf0 (fundamental sig ws [] Zero [] [] lvl e (STList s a) [] SSubId TSNil SEONil SEnvNil deriv) of
                    MkSListVal (SLVFin (SLVNil st)) -> SCLNil st
                    MkSListVal (SLVFin (SLVCons _ x xs _ st _ _)) -> SCLCons x xs st
                    MkSListVal (SLVInfty _ (SLVNil st)) -> SCLNil st
                    MkSListVal (SLVInfty _ (SLVCons _ x xs _ st _ _)) -> SCLCons x xs st

-- | Canonical form theorem for closed sized coinductive values (at both 'SL0' and 'SL1').
sizedCanonicalNu ::
    foreach (sig :: SSig) (lvl :: SLevel) (d :: Nat) (cons :: List SConSpec) (s :: ExtSizeExpr) (args :: List STy) (e :: SExpr) ->
    WfSizedSig sig ->
    Lookup sig d (MkSDecl CoinductiveDecl arity cons) ->
    SHasType sig [] Zero [] lvl e (STNu d s args) ->
    SCanonicalNu d cons e
sizedCanonicalNu sig lvl d cons s args e ws ld deriv =
    let wf0 = wf0From1Nu (shasTypeWf Zero [] lvl (STNu d s args) WfCtxNil deriv)
     in case parSubstIdAt Zero e of
            Refl -> case instSTyTypesNil Zero (STNu d s args) wf0 of
                Refl -> case lookupDeclConsEq ld of
                    Refl -> case lookupWfSDecl ws ld of
                        WfSDecl wfCons -> case redAtToRed0 @sig @[] @(STNu d s args) @e lvl wf0 (fundamental sig ws [] Zero [] [] lvl e (STNu d s args) [] SSubId TSNil SEONil SEnvNil deriv) of
                            MkNuVal (NuFin (MkNuValFin c _ es lp st _)) -> case lookupPathToConNu @sig @args @(Red0Bin sig (NuDeclTree sig d args)) @BPHere cons wfCons lp Refl of
                                MkLookupPathConNu fs lc _ Refl -> MkSCanonicalNu c fs es lc st
                            MkNuVal (NuInfty fn) -> case fn Zero of
                                MkNuValFin c _ es lp st _ -> case lookupPathToConNu @sig @args @(Red0Bin sig (NuDeclTree sig d args)) @BPHere cons wfCons lp Refl of
                                    MkLookupPathConNu fs lc _ Refl -> MkSCanonicalNu c fs es lc st

-- | Helper extracting an @n@-element 'StreamPrefix' from a 'NuValFin' witness of a standard stream declaration.
observeNuStream ::
    foreach (sig :: SSig) (d :: Nat) (a :: STy) (n :: Nat) (e :: SExpr) ->
    Lookup sig d (MkSDecl CoinductiveDecl (Succ Zero) [MkSCon False [STVar Zero, STDelayed (EFin (SVar Zero)) (STNu d (EFin (SVar Zero)) [STVar Zero])]]) ->
    NuValFin (Red0Bin sig (NuDeclTree sig d [a])) d (NuDeclCodes sig d) n [] e ->
    StreamPrefix d n e
observeNuStream _ _ _ Zero _ _ _ = SPZero
observeNuStream sig d a (Succ n') _ ld nv = case lookupDeclConsEq ld of
    Refl -> case nv of
        MkNuValFin Zero _ es LPHere st fs -> case fs of
            INFsCons (INBase rh) (INFsCons (INDelaySelf _ fn) INFsNil) -> case es of
                h : rest -> case rest of
                    t : rest2 -> case rest2 of
                        [] ->
                            SPSucc h t st (red0Norm @sig (shiftSTySize Zero a) rh) (observeNuStream sig d a n' (SEForce t) ld (fn n' (leRefl (Succ n'))))
        MkNuValFin (Succ _) _ _ (LPThere lp') _ _ -> case lp' of {}

-- | Observe an @n@-element prefix of a finitely sized stream @Stream (natToSize n) a@.
sizedObserveStreamN ::
    foreach (sig :: SSig) (d :: Nat) (a :: STy) (n :: Nat) (e :: SExpr) ->
    WfSizedSig sig ->
    Lookup sig d (MkSDecl CoinductiveDecl (Succ Zero) [MkSCon False [STVar Zero, STDelayed (EFin (SVar Zero)) (STNu d (EFin (SVar Zero)) [STVar Zero])]]) ->
    SHasType sig [] Zero [] SL0 e (STNu d (EFin (natToSize n)) [a]) ->
    StreamPrefix d n e
sizedObserveStreamN sig d a n e ws ld deriv =
    let wfA = shasTypeWf Zero [] SL0 (STNu d (EFin (natToSize n)) [a]) WfCtxNil deriv
     in case parSubstIdAt Zero e of
            Refl -> case instSTyTypesNil Zero (STNu d (EFin (natToSize n)) [a]) wfA of
                Refl -> case evalSizeNat [] n of
                    Refl -> case fundamental sig ws [] Zero [] [] SL0 e (STNu d (EFin (natToSize n)) [a]) [] SSubId TSNil SEONil SEnvNil deriv of
                        MkNuVal (NuFin nv) -> observeNuStream sig d a n e ld nv

-- | Observe an arbitrary @n@-element prefix of a co-infinite stream @Stream EInfty a@ (e.g., @fibs@).
sizedObserveCoInfStreamN ::
    foreach (sig :: SSig) (d :: Nat) (a :: STy) (n :: Nat) (e :: SExpr) ->
    WfSizedSig sig ->
    Lookup sig d (MkSDecl CoinductiveDecl (Succ Zero) [MkSCon False [STVar Zero, STDelayed (EFin (SVar Zero)) (STNu d (EFin (SVar Zero)) [STVar Zero])]]) ->
    SHasType sig [] Zero [] SL0 e (STNu d EInfty [a]) ->
    StreamPrefix d n e
sizedObserveCoInfStreamN sig d a n e ws ld deriv =
    let wfA = shasTypeWf Zero [] SL0 (STNu d EInfty [a]) WfCtxNil deriv
     in case parSubstIdAt Zero e of
            Refl -> case instSTyTypesNil Zero (STNu d EInfty [a]) wfA of
                Refl -> case fundamental sig ws [] Zero [] [] SL0 e (STNu d EInfty [a]) [] SSubId TSNil SEONil SEnvNil deriv of
                    MkNuVal (NuInfty fn) -> observeNuStream sig d a n e ld (fn n)
